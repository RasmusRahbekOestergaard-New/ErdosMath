import Rudin.Continuum.Existence
import Rudin.Continuum.Indec
import Rudin.Separators

/-!
# Two disjoint separating sets

In the coordinates of a stage, a vertical cut `{x₀} × [0, 1]` through the strip splits it into a
left and a right part. A set `K` inside the stage that has points on both sides, away from the
cut, is therefore disconnected once the cut is removed. Applied to `I` and the chain `Γ₀`, with
`a` and `c` in the two end links, two different cuts give two disjoint separating sets.
-/

open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

/-- The vertical cut `{x₀} × [0, 1]`, in the coordinates of a stage. -/
def Stage.cut (S : Stage E) (x₀ : ℝ) : Set E := S.φ '' ({x₀} ×ˢ Icc 0 1)

theorem Stage.isCompact_image {S : Stage E} {s : Set (ℝ × ℝ)} (hs : IsCompact s)
    (hsr : s ⊆ rect S.L) : IsCompact (S.φ '' s) :=
  hs.image_of_continuousOn (S.emb.cont.mono hsr)

theorem Stage.isClosed_cut (S : Stage E) {x₀ : ℝ} (h0 : 0 ≤ x₀) (hL : x₀ ≤ S.L) :
    IsClosed (S.cut x₀) :=
  (Stage.isCompact_image (isCompact_singleton.prod isCompact_Icc)
    (prod_mono (singleton_subset_iff.2 ⟨h0, hL⟩) subset_rfl)).isClosed

theorem Stage.disjoint_cut (S : Stage E) {x₀ x₁ : ℝ} (h0 : 0 ≤ x₀) (h0L : x₀ ≤ S.L) (h1 : 0 ≤ x₁)
    (h1L : x₁ ≤ S.L) (hne : x₀ ≠ x₁) : Disjoint (S.cut x₀) (S.cut x₁) := by
  rw [disjoint_iff_inter_eq_empty, Stage.cut, Stage.cut,
    ← S.emb.inj.image_inter (prod_mono (singleton_subset_iff.2 ⟨h0, h0L⟩) subset_rfl)
      (prod_mono (singleton_subset_iff.2 ⟨h1, h1L⟩) subset_rfl), image_eq_empty]
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, -⟩, ⟨h, -⟩⟩
  exact hne h

/-- A set inside a stage with points in the first and the last link is disconnected by
removing a cut through the middle. -/
theorem Stage.not_isPreconnected_diff_cut (S : Stage E) {K : Set E}
    (hK : K ⊆ S.φ '' rect S.L) {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < S.L) {p q : E}
    (hp : p ∈ K) (hp0 : p ∈ S.φ '' slink 0) (hq : q ∈ K) (hq1 : q ∈ S.φ '' slink (S.L - 1)) :
    ¬ IsPreconnected (K \ (K ∩ S.cut x₀)) := by
  have hL : 1 ≤ S.L := by have := S.lt; omega
  have hLr : ((S.L - 1 : ℕ) : ℝ) = S.L - 1 := by rw [Nat.cast_sub hL]; simp
  set t := S.φ '' (Icc 0 x₀ ×ˢ Icc 0 1)
  set t' := S.φ '' (Icc x₀ S.L ×ˢ Icc 0 1)
  have htr : Icc 0 x₀ ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl
  have ht'r : Icc x₀ S.L ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (Icc_subset_Icc (by linarith) le_rfl) subset_rfl
  have hcutr : {x₀} ×ˢ Icc (0 : ℝ) 1 ⊆ rect S.L :=
    prod_mono (singleton_subset_iff.2 ⟨by linarith, by linarith⟩) subset_rfl
  have hnot : ∀ {r : ℝ × ℝ}, r ∈ rect S.L → r.1 ≠ x₀ → S.φ r ∉ S.cut x₀ := by
    rintro r hr hrx ⟨r', ⟨hr'x, hr'y⟩, hrr'⟩
    rw [mem_singleton_iff] at hr'x
    have := S.emb.inj (hcutr ⟨mem_singleton_iff.2 hr'x, hr'y⟩) hr hrr'
    exact hrx (this ▸ hr'x)
  rw [isPreconnected_closed_iff]
  intro H
  obtain ⟨y, ⟨hyK, hyF⟩, hyt, hyt'⟩ := H t t'
    (Stage.isCompact_image (isCompact_Icc.prod isCompact_Icc) htr).isClosed
    (Stage.isCompact_image (isCompact_Icc.prod isCompact_Icc) ht'r).isClosed
    (by
      rintro y ⟨hyK, -⟩
      obtain ⟨r, ⟨⟨hr0, hrL⟩, hry⟩, rfl⟩ := hK hyK
      rcases le_total r.1 x₀ with h | h
      · exact Or.inl ⟨r, ⟨⟨hr0, h⟩, hry⟩, rfl⟩
      · exact Or.inr ⟨r, ⟨⟨h, hrL⟩, hry⟩, rfl⟩)
    (by
      obtain ⟨r, ⟨⟨hr0, hr1⟩, hry⟩, rfl⟩ := hp0
      refine ⟨S.φ r, ⟨hp, fun h => hnot (slink_subset_rect (i := 0) (L := S.L) (by omega) ⟨⟨hr0, hr1⟩, hry⟩)
        ?_ h.2⟩, r, ⟨⟨by simpa using hr0, by simp at hr1; linarith⟩, hry⟩, rfl⟩
      simp at hr1; intro h; linarith)
    (by
      obtain ⟨r, hmem, rfl⟩ := hq1
      have hrr := slink_subset_rect (i := S.L - 1) (L := S.L) (by omega) hmem
      obtain ⟨⟨hr0, hr1⟩, hry⟩ := hmem
      rw [hLr] at hr0 hr1
      refine ⟨S.φ r, ⟨hq, fun h => hnot hrr ?_ h.2⟩, r, ⟨⟨by linarith, by linarith⟩, hry⟩, rfl⟩
      intro h; linarith)
  apply hyF ⟨hyK, ?_⟩
  have : t ∩ t' = S.cut x₀ := by
    rw [Stage.cut, ← S.emb.inj.image_inter htr ht'r]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, hy⟩, ⟨⟨h2, _⟩, _⟩⟩; exact ⟨le_antisymm h1 h2, hy⟩
    · rintro ⟨rfl, hy⟩; exact ⟨⟨⟨by linarith, le_rfl⟩, hy⟩, ⟨⟨le_rfl, by linarith⟩, hy⟩⟩
  exact this ▸ ⟨hyt, hyt'⟩

end Chains

namespace Plane

open Chains

/-- The cut `{x₀} × [0, 1]` in the coordinates of `Γ₀`, intersected with `I`, separates `I`
when `1 < x₀ < L - 1`. -/
theorem isSeparator_cut {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < (stage 0).L) :
    IsSeparator Q.I (Q.I ∩ (stage 0).cut x₀) := by
  have hL : 1 ≤ (stage 0).L := by have := (stage 0).lt; omega
  have hIs : Q.I ⊆ (stage 0).φ '' rect (stage 0).L := by
    rw [← star_toChain (stage 0).emb hL]
    exact Q.I_subset_star 0
  rw [isSeparator_iff]
  refine ⟨Q.isCompact_I.isClosed.inter ((stage 0).isClosed_cut (by linarith) (by linarith)),
    inter_subset_left, ?_⟩
  obtain ⟨ha, -, hc⟩ := Q.abc_mem_I
  rcases ((Q.type_mod 0).1).ends with ⟨ha0, hc1⟩ | ⟨hc0, ha1⟩
  · exact (stage 0).not_isPreconnected_diff_cut hIs h1 h2 ha ha0 hc hc1
  · exact (stage 0).not_isPreconnected_diff_cut hIs h1 h2 hc hc0 ha ha1

/-- There are two disjoint separating sets. -/
theorem exists_disjoint_separators :
    ∃ S T, IsSeparator Q.I S ∧ IsSeparator Q.I T ∧ Disjoint S T := by
  have h3 : (3 : ℝ) ≤ (stage 0).L := by exact_mod_cast (show 3 ≤ (stage 0).L by have := (stage 0).lt; have := (stage 0).one_le; omega)
  refine ⟨_, _, isSeparator_cut (x₀ := 5 / 4) (by norm_num) (by linarith),
    isSeparator_cut (x₀ := 7 / 4) (by norm_num) (by linarith), ?_⟩
  exact ((stage 0).disjoint_cut (by norm_num) (by linarith) (by norm_num) (by linarith)
    (by norm_num)).mono inter_subset_right inter_subset_right

end Plane

end Erdos910.Rudin
