import Rudin.Continuum.Sections
import Rudin.Continuum.Chart
import Rudin.Composants

/-!
# Proper subcontinua of `I` and sections (Rudin 1.5 (b))

**1.5 (b).** The intersection of a composant of `I` and a section `W` lies in the union of
countably many components of `W`.

A composant is a countable union of proper subcontinua (`composant_subset_iUnion_piece`), so it
is enough to show this for one proper subcontinuum `X` (closed, preconnected, `X ≠ I`). The proof
finds a stage `t`, an interval `[c, e]` over one run and a height `y` such that `[c, e] × {y}` lies
in `I` (in the coordinates of stage `t`) and every point of `X ∩ W` lies on it. A segment `g [c, e]`
inside `I` meets `W` in countably many components: each point of `g [c, e] ∩ W` is joined inside
`W` to the image of a rational point (`exists_countable_cover`).

The stage is found as follows. Write `Xₜ` for `X` in the coordinates of stage `t`. Since `X` is
connected and the chart is injective on a compact set, `Xₜ` cannot be split by two closed sets
(`split_pre`).
* `X` contains none of `a`, `b`, `c`. For large `t`, `X` misses the first, middle and last links,
  so `Xₜ` lies over one run. Over a run `I` has no vertical interval, so between two heights of
  `Xₜ` there is a height that `Xₜ` misses, which splits `Xₜ`. Hence `Xₜ` has one height.
* `X` contains the special point `pt r` but not `pt (r + 1)`. At stages `t ≡ r (mod 3)`, `pt r`
  is in the first link and `pt (r + 1)` in the middle link, so `Xₜ` lies left of the middle link.
  Unfolding three steps, a point of `Xₜ` over the left run comes from a point of `Xₜ₊₃` over the
  left run, and heights are multiplied by `N₁ N₂ N₃ ≥ 216`. So the points of `Xₜ` over the left
  run all have one height. For large `t` the first link misses `W`, so `X ∩ W` lies over the left
  run.
* `X` contains `pt r` and `pt (r + 2)`: then `X = I`. At stages `t ≡ r` they lie in the first and
  last links, and the link of a point of `I \ X` would split `Xₜ`.

Compared with the paper, the conclusion is an inclusion rather than an equality, and the arc
structure of the components is not needed: this is the form that Lemma 1 uses.
-/

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

/-! ### Generic tools -/

section generic

variable {Z : Type*} [TopologicalSpace Z]

/-- A closed preconnected set inside the injective continuous image of a compact set: its
preimage cannot be split by two closed sets. -/
theorem split_preimage [T2Space Z] {K : Set (ℝ × ℝ)} {φ : ℝ × ℝ → Z} (hK : IsCompact K)
    (hφ : ContinuousOn φ K) (hinj : InjOn φ K) {X : Set Z} (hXp : IsPreconnected X)
    (hXc : IsClosed X) (hXK : X ⊆ φ '' K) {A B : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hB : IsClosed B) (hcov : ∀ p ∈ K, φ p ∈ X → p ∈ A ∨ p ∈ B)
    (hdis : ∀ p ∈ K, φ p ∈ X → p ∈ A → p ∉ B) :
    (∀ p ∈ K, φ p ∈ X → p ∈ A) ∨ (∀ p ∈ K, φ p ∈ X → p ∈ B) := by
  set P := K ∩ φ ⁻¹' X with hP
  have hPc : IsCompact P :=
    hK.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hK.isClosed hXc) inter_subset_left
  have himg : ∀ C : Set (ℝ × ℝ), IsClosed C → IsClosed (φ '' (P ∩ C)) := fun C hC =>
    ((hPc.inter_right hC).image_of_continuousOn
      (hφ.mono (inter_subset_left.trans inter_subset_left))).isClosed
  have hXsub : X ⊆ φ '' (P ∩ A) ∪ φ '' (P ∩ B) := by
    intro x hx
    obtain ⟨p, hpK, rfl⟩ := hXK hx
    rcases hcov p hpK hx with h | h
    · exact Or.inl ⟨p, ⟨⟨hpK, hx⟩, h⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨⟨hpK, hx⟩, h⟩, rfl⟩
  have hempty : X ∩ (φ '' (P ∩ A) ∩ φ '' (P ∩ B)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨-, ⟨a, ⟨⟨haK, haX⟩, haA⟩, rfl⟩, ⟨b, ⟨⟨hbK, -⟩, hbB⟩, hab⟩⟩
    refine hdis a haK haX haA ?_
    rw [← hinj hbK haK hab]
    exact hbB
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hXp _ _ (himg A hA) (himg B hB) hXsub
      hempty with h | h
  · left
    intro p hpK hpX
    obtain ⟨a, ⟨⟨haK, -⟩, haA⟩, hap⟩ := h hpX
    rwa [hinj haK hpK hap] at haA
  · right
    intro p hpK hpX
    obtain ⟨a, ⟨⟨haK, -⟩, haB⟩, hap⟩ := h hpX
    rwa [hinj haK hpK hap] at haB

/-- A segment `g [α, β]` inside `Y` meets an open set `O` in countably many components of
`Y ∩ O`: those of the images of rational points (and of `α`). -/
theorem exists_countable_cover {g : ℝ → Z} {α β : ℝ} (hg : ContinuousOn g (Icc α β))
    {Y O : Set Z} (hY : g '' Icc α β ⊆ Y) (hO : IsOpen O) :
    ∃ T : Set Z, T.Countable ∧ T ⊆ Y ∩ O ∧
      ∀ x ∈ Icc α β, g x ∈ O → ∃ t ∈ T, g x ∈ connectedComponentIn (Y ∩ O) t := by
  set D : Set ℝ := {q | q ∈ Icc α β ∧ g q ∈ O ∧ (q = α ∨ q ∈ range ((↑) : ℚ → ℝ))} with hD
  refine ⟨g '' D, ?_, ?_, ?_⟩
  · refine Countable.image ?_ _
    refine ((countable_range ((↑) : ℚ → ℝ)).insert α).mono ?_
    rintro q ⟨-, -, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro _ ⟨q, ⟨hq, hqO, -⟩, rfl⟩
    exact ⟨hY (mem_image_of_mem g hq), hqO⟩
  · intro x hx hxO
    -- a neighbourhood of `x` in `[α, β]` mapped into `O`
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ y ∈ Icc α β, dist y x < ε → g y ∈ O := by
      have := (hg x hx).preimage_mem_nhdsWithin (hO.mem_nhds hxO)
      rcases Metric.mem_nhdsWithin_iff.1 this with ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun y hy hyx => h ⟨mem_ball.2 hyx, hy⟩⟩
    -- a point of `D` close to `x`
    obtain ⟨q, hqD, hqx⟩ : ∃ q ∈ D, dist q x < ε := by
      rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
      · have hxa : x = α := by linarith [hx.1, hx.2]
        refine ⟨α, ⟨⟨le_rfl, by linarith⟩, by rw [← hxa]; exact hxO, Or.inl rfl⟩, ?_⟩
        rw [hxa, dist_self]
        exact hε
      · have hlt : max α (x - ε) < min β (x + ε) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨hab, by linarith [hx.1]⟩, ⟨by linarith [hx.2], by linarith⟩⟩
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        have hrI : (r : ℝ) ∈ Icc α β :=
          ⟨(le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _)⟩
        have hrx : dist (r : ℝ) x < ε := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [le_max_right α (x - ε), min_le_right β (x + ε)]
        exact ⟨r, ⟨hrI, hball _ hrI hrx, Or.inr ⟨r, rfl⟩⟩, hrx⟩
    refine ⟨g q, mem_image_of_mem g hqD, ?_⟩
    have hsub : uIcc x q ⊆ Icc α β := uIcc_subset_Icc hx hqD.1
    have hconn : IsPreconnected (g '' uIcc x q) := isPreconnected_uIcc.image _ (hg.mono hsub)
    have hin : g '' uIcc x q ⊆ Y ∩ O := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨hY (mem_image_of_mem g (hsub hy)), hball y (hsub hy) ?_⟩
      rw [Real.dist_eq]
      rw [Real.dist_eq] at hqx
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hy) hqx
    exact hconn.subset_connectedComponentIn (mem_image_of_mem g right_mem_uIcc) hin
      (mem_image_of_mem g left_mem_uIcc)

end generic

namespace Plane

open Chains
open RudinSeq (Section)

/-! ### `X` in the coordinates of a stage -/

/-- `X`, in the coordinates of the stage of `Γ t`. -/
def pre (X : Set E) (t : ℕ) : Set (ℝ × ℝ) := {p | p ∈ rect (stage t).L ∧ (stage t).φ p ∈ X}

theorem I_subset_image (t : ℕ) : Q.I ⊆ (stage t).φ '' rect (stage t).L := by
  rw [I_eq t]
  exact image_mono (Islice_subset_rect _ _)

theorem pre_subset_Islice {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    p ∈ Islice (base planeHomeomorph) (t + 1) := by
  have h := hXI hp.2
  rw [I_eq t] at h
  obtain ⟨p', hp', he⟩ := h
  rwa [(stage t).emb.inj (Islice_subset_rect _ _ hp') hp.1 he] at hp'

/-- `Xₜ` cannot be split by two closed sets. -/
theorem split_pre {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (t : ℕ) {A B : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : ∀ p ∈ pre X t, p ∈ A ∨ p ∈ B) (hdis : ∀ p ∈ pre X t, p ∈ A → p ∉ B) :
    (∀ p ∈ pre X t, p ∈ A) ∨ (∀ p ∈ pre X t, p ∈ B) := by
  have := split_preimage (isCompact_rect _) (stage t).emb.cont (stage t).emb.inj hXp hXc
    (hXI.trans (I_subset_image t)) hA hB (fun p hp hpX => hcov p ⟨hp, hpX⟩)
    (fun p hp hpX => hdis p ⟨hp, hpX⟩)
  exact this.imp (fun h p hp => h p hp.1 hp.2) (fun h p hp => h p hp.1 hp.2)

/-- A point of `Xₜ` is not over a link that misses `X`. -/
theorem off_link {X : Set E} {t i : ℕ} (h : Disjoint ((stage t).φ '' slink i) X) {p : ℝ × ℝ}
    (hp : p ∈ pre X t) : p.1 < i ∨ (i : ℝ) + 1 < p.1 := by
  by_contra hc
  push Not at hc
  exact disjoint_left.1 h ⟨p, ⟨⟨hc.1, hc.2⟩, hp.1.2⟩, rfl⟩ hp.2

/-- Every point of `Xₜ` comes from a point of `Xₜ₊₁`. -/
theorem pullback {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t) :
    ∃ p' ∈ pre X (t + 1), stepOf (base planeHomeomorph) (t + 1) p' = p := by
  have h := hXI hp.2
  rw [I_eq (t + 1)] at h
  obtain ⟨p', hp'S, he⟩ := h
  have hp'r := Islice_subset_rect _ _ hp'S
  have hmap : stepOf (base planeHomeomorph) (t + 1) p' ∈ rect (stage t).L :=
    orect_subset_rect _ (stepOf_mapsTo _ (t + 1) hp'r)
  have he' : (stage t).φ (stepOf (base planeHomeomorph) (t + 1) p') = (stage t).φ p := by
    rw [← he, φ_succ _ (t + 1)]
    rfl
  refine ⟨p', ⟨hp'r, ?_⟩, (stage t).emb.inj hmap hp.1 he'⟩
  rw [he]
  exact hp.2

/-- The point of `Xₜ₊₁` over a point of `Xₜ` over a run: the outgoing lane (only over the right
run) or the returning lane. -/
theorem pullback_decode {X : Set E} (hXI : X ⊆ Q.I) {t : ℕ} {p : ℝ × ℝ} (hp : p ∈ pre X t)
    (hx : Good (stage t).L (stage t).m p.1) :
    ∃ p' ∈ pre X (t + 1),
      (((stage t).m : ℝ) + 1 ≤ p.1 ∧ p'.1 ∈ Icc (1 : ℝ) (stage (t + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2 - 1) ∨
      (p'.1 ∈ Icc (((stage (t + 1)).m : ℝ) + 1) ((stage (t + 1)).L - 1) ∧
        p'.2 = 5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2) := by
  obtain ⟨p', hp', he⟩ := pullback hXI hp
  obtain ⟨hn, hs⟩ := nums_spec (base planeHomeomorph) (t + 1)
  rw [hs] at he
  refine ⟨p', hp', ?_⟩
  rcases hn.decode (x := p.1) (y := p.2) hx hp'.1 he with ⟨h1, rfl, -⟩ | ⟨rfl, -⟩
  · left
    have hr : p.1 ∈ Icc ((stage t).m + 1 : ℝ) ((stage t).L - 1) := ⟨h1, (hx.bounds hn.hmL).2⟩
    exact ⟨h1, hn.run₁ hr, rfl⟩
  · right
    exact ⟨hn.run₂ hx, rfl⟩

/-! ### Links that miss a closed set -/

/-- The links containing a point outside a closed set `F` eventually miss `F`. -/
theorem eventually_disjoint {F : Set E} (hF : IsClosed F) {z : E} (hz : z ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → ∀ i < (stage t).L, z ∈ (stage t).φ '' slink i →
      Disjoint ((stage t).φ '' slink i) F := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl z hz
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε
  refine ⟨n₀, fun t ht i hi hzi => ?_⟩
  have hbdd : Bornology.IsBounded ((stage t).φ '' slink i) :=
    ((isCompact_slink i).image_of_continuousOn
      ((stage t).emb.cont.mono (slink_subset_rect hi))).isBounded
  have hd : diam ((stage t).φ '' slink i) < 1 / ((t : ℝ) + 1) := Q.diam_lt t i hi
  have htn : 1 / ((t : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right ht 1)
  refine disjoint_left.2 fun w hw hwF => hball ?_ hwF
  rw [mem_ball]
  have := dist_le_diam_of_mem hbdd hw hzi
  linarith

theorem pt_mem_dlink (r : Fin 3) (t : ℕ) :
    pt (base planeHomeomorph) r ∈ (stage t).dlink (r - t) :=
  interior_subset (pt_mem _ r t)

/-- The designated link containing a special point outside a closed set `F` eventually
misses `F`. -/
theorem dlink_disjoint {F : Set E} (hF : IsClosed F) {r : Fin 3}
    (hr : pt (base planeHomeomorph) r ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → Disjoint ((stage t).dlink (r - t)) F := by
  obtain ⟨n₀, h⟩ := eventually_disjoint hF hr
  refine ⟨n₀, fun t ht => ?_⟩
  obtain ⟨i, hi, he⟩ := (stage t).dlink_eq_link (r - t)
  have hm := pt_mem_dlink r t
  rw [he] at hm ⊢
  exact h t ht i hi hm

theorem exists_stage_mod (n₀ : ℕ) (r : Fin 3) : ∃ t, n₀ ≤ t ∧ (t : Fin 3) = r := by
  refine ⟨3 * n₀ + r.val, by omega, ?_⟩
  have := r.isLt
  apply Fin.ext
  rw [Fin.val_natCast]
  omega

theorem cast_add_three {t : ℕ} {r : Fin 3} (ht : (t : Fin 3) = r) :
    ((t + 1 + 1 + 1 : ℕ) : Fin 3) = r := by
  rw [Fin.ext_iff, Fin.val_natCast] at ht ⊢
  omega

/-- No special point is in the closure of a section. -/
theorem pt_notMem_closure (W : Section Q) (r : Fin 3) :
    pt (base planeHomeomorph) r ∉ closure W.carrier := by
  have hcl : IsClosed W.links := by
    rw [Section.links_eq]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((stage W.k).emb.cont.mono (box_subset_rect W subset_rfl subset_rfl))).isClosed
  have hsub : closure W.carrier ⊆ W.links :=
    closure_minimal (inter_subset_right.trans interior_subset) hcl
  intro h
  obtain ⟨l, hl, hlink⟩ := mem_iUnion₂.1 (hsub h)
  have := W.nobad l hl.1 hl.2
  rcases pt_cases (base planeHomeomorph) r with e | e | e <;> rw [e] at hlink
  · exact this.1 hlink
  · exact this.2.1 hlink
  · exact this.2.2 hlink

/-! ### One height over a run -/

/-- If `Xₜ` lies over one run, all its points have the same height. -/
theorem eq_height {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) {p q : ℝ × ℝ} (hp : p ∈ pre X t)
    (hq : q ∈ pre X t) : p.2 = q.2 := by
  have key : ∀ p ∈ pre X t, ∀ q ∈ pre X t, ¬ p.2 < q.2 := by
    intro p hp q hq hlt
    -- a height between them with no point of `I` over the run
    obtain ⟨y₀, hy₀, hy₀S⟩ : ∃ y₀ ∈ Icc p.2 q.2,
        (p.1, y₀) ∉ Islice (base planeHomeomorph) (t + 1) := by
      by_contra hc
      push Not at hc
      have := Islice_noInterval _ (hrun _ (hsub p hp) _ (hsub p hp)).good_left hc
      linarith
    have hnone : ∀ r ∈ pre X t, r.2 ≠ y₀ := by
      intro r hr hry
      apply hy₀S
      have := Islice_indep _ (x := r.1) (y := r.2) (hrun _ (hsub r hr) _ (hsub p hp))
        (pre_subset_Islice hXI hr)
      rwa [hry] at this
    rcases split_pre hXc hXp hXI t (A := {r | r.2 ≤ y₀}) (B := {r | y₀ ≤ r.2})
        (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
        (fun r _ => le_total r.2 y₀)
        (fun r hr (h1 : r.2 ≤ y₀) (h2 : y₀ ≤ r.2) => hnone r hr (le_antisymm h1 h2)) with h | h
    · exact hnone q hq (le_antisymm (h q hq) hy₀.2)
    · exact hnone p hp (le_antisymm hy₀.1 (h p hp))
  exact le_antisymm (not_lt.1 (key q hq p hp)) (not_lt.1 (key p hp q hq))

/-- If `Xₜ` lies over one run, it lies on a horizontal segment of `I`. -/
theorem line_of_run {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) :
    ∃ c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e ∧ p.2 = y := by
  by_cases hne : (pre X t).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨c, e, p₀.2, fun x hx => ?_,
      fun p hp => ⟨hsub p hp, eq_height hXc hXp hXI hrun hsub hp hp₀⟩⟩
    exact Islice_indep _ (x := p₀.1) (y := p₀.2) (hrun _ (hsub p₀ hp₀) _ hx)
      (pre_subset_Islice hXI hp₀)
  · exact ⟨1, 0, 0, fun x hx => absurd (hx.1.trans hx.2) (by norm_num),
      fun p hp => absurd ⟨p, hp⟩ hne⟩

/-! ### The three cases -/

/-- **Two special points.** A proper subcontinuum cannot contain `pt r` and `pt (r + 2)`. -/
theorem not_two_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (hne : X ≠ Q.I) {r : Fin 3} (h0 : pt (base planeHomeomorph) r ∈ X)
    (h2 : pt (base planeHomeomorph) (r + 2) ∈ X) : False := by
  obtain ⟨q, hqI, hqX⟩ : ∃ q ∈ Q.I, q ∉ X := not_subset.1 fun h => hne (hXI.antisymm h)
  obtain ⟨n₀, hn₀⟩ := eventually_disjoint hXc hqX
  obtain ⟨t, htn, ht⟩ := exists_stage_mod n₀ r
  have hLm := (stage t).lt
  -- the link containing `q` misses `X`
  obtain ⟨q', hq'r, hq'⟩ := I_subset_image t hqI
  obtain ⟨l, hl, hq'l⟩ := mem_iUnion₂.1 (rect_subset_iUnion (by omega) hq'r)
  have hdis := hn₀ t htn l hl ⟨q', hq'l, hq'⟩
  -- the two special points are in the end links
  have hp0 : pt (base planeHomeomorph) r ∈ (stage t).φ '' slink 0 := by
    have := pt_mem_dlink r t
    rw [ht, sub_self] at this
    exact this
  have hp2 : pt (base planeHomeomorph) (r + 2) ∈ (stage t).φ '' slink ((stage t).L - 1) := by
    have := pt_mem_dlink (r + 2) t
    rw [ht, add_sub_cancel_left] at this
    exact this
  obtain ⟨p₀, hp₀s, hp₀e⟩ := hp0
  obtain ⟨p₁, hp₁s, hp₁e⟩ := hp2
  have hp₀ : p₀ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₀s, by rw [hp₀e]; exact h0⟩
  have hp₁ : p₁ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₁s, by rw [hp₁e]; exact h2⟩
  have hlL : (l : ℝ) + 1 ≤ (stage t).L := by exact_mod_cast hl
  have hcast : (((stage t).L - 1 : ℕ) : ℝ) = (stage t).L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hx0 : p₀.1 < l := by
    rcases off_link hdis hp₀ with h | h
    · exact h
    · exfalso
      have := hp₀s.1.2
      simp only [Nat.cast_zero, zero_add] at this
      linarith
  have hx1 : (l : ℝ) + 1 < p₁.1 := by
    rcases off_link hdis hp₁ with h | h
    · exfalso
      have := hp₁s.1.1
      rw [hcast] at this
      linarith
    · exact h
  rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ l}) (B := {p | (l : ℝ) + 1 ≤ p.1})
      (isClosed_le continuous_fst continuous_const) (isClosed_le continuous_const continuous_fst)
      (fun p hp => by
        rcases off_link hdis hp with h | h
        exacts [Or.inl h.le, Or.inr h.le])
      (fun p _ (h1 : p.1 ≤ l) (h2 : (l : ℝ) + 1 ≤ p.1) => by linarith) with h | h
  · have : p₁.1 ≤ l := h p₁ hp₁
    linarith
  · have : (l : ℝ) + 1 ≤ p₀.1 := h p₀ hp₀
    linarith

/-- **No special point.** Then for a large stage `Xₜ` lies over one run. -/
theorem line_of_no_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (W : Section Q) (hbad : ∀ r : Fin 3, pt (base planeHomeomorph) r ∉ X) :
    ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y := by
  choose n hn using fun r => dlink_disjoint hXc (hbad r)
  set t := Finset.univ.sup n with htdef
  have hmiss : ∀ j : Fin 3, Disjoint ((stage t).dlink j) X := by
    intro j
    have := hn (j + t) t (Finset.le_sup (f := n) (Finset.mem_univ _))
    rwa [add_sub_cancel_right] at this
  have h0 : Disjoint ((stage t).φ '' slink 0) X := hmiss 0
  have hm : Disjoint ((stage t).φ '' slink (stage t).m) X := hmiss 1
  have hL : Disjoint ((stage t).φ '' slink ((stage t).L - 1)) X := hmiss 2
  have hLm := (stage t).lt
  have hcast : (((stage t).L - 1 : ℕ) : ℝ) = (stage t).L - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hx0 : ∀ p ∈ pre X t, 1 < p.1 := by
    intro p hp
    rcases off_link h0 hp with h | h
    · simp only [Nat.cast_zero] at h
      linarith [hp.1.1.1]
    · simpa using h
  have hxL : ∀ p ∈ pre X t, p.1 < (stage t).L - 1 := by
    intro p hp
    rcases off_link hL hp with h | h
    · rwa [hcast] at h
    · rw [hcast] at h
      linarith [hp.1.1.2]
  suffices H : ∃ c e : ℝ, (∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x') ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e by
    obtain ⟨c, e, hrun, hsub⟩ := H
    obtain ⟨c', e', y, hline, hpt⟩ := line_of_run hXc hXp hXI hrun hsub
    exact ⟨t, c', e', y, hline, fun p hp _ => hpt p hp⟩
  rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ (stage t).m})
      (B := {p | ((stage t).m : ℝ) + 1 ≤ p.1})
      (isClosed_le continuous_fst continuous_const) (isClosed_le continuous_const continuous_fst)
      (fun p hp => by
        rcases off_link hm hp with h | h
        exacts [Or.inl h.le, Or.inr h.le])
      (fun p _ (h1 : p.1 ≤ (stage t).m) (h2 : ((stage t).m : ℝ) + 1 ≤ p.1) => by linarith)
      with h | h
  · exact ⟨1, (stage t).m, fun x hx x' hx' => Or.inl ⟨hx, hx'⟩,
      fun p hp => ⟨(hx0 p hp).le, h p hp⟩⟩
  · exact ⟨(stage t).m + 1, (stage t).L - 1, fun x hx x' hx' => Or.inr ⟨hx, hx'⟩,
      fun p hp => ⟨h p hp, (hxL p hp).le⟩⟩

/-- **One special point.** If `X` contains `pt r` but not `pt (r + 1)`, then at a large stage
`t ≡ r` the points of `Xₜ` over `W` lie on a horizontal segment of `I` over the left run. -/
theorem line_of_one_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X)
    (hXI : X ⊆ Q.I) (W : Section Q) {r : Fin 3} (hr : pt (base planeHomeomorph) r ∈ X)
    (hr1 : pt (base planeHomeomorph) (r + 1) ∉ X) :
    ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y := by
  obtain ⟨n₁, hn₁⟩ := dlink_disjoint hXc hr1
  obtain ⟨n₂, hn₂⟩ := dlink_disjoint isClosed_closure (pt_notMem_closure W r)
  set s₀ := max n₁ n₂ with hs₀
  -- at stages `t ≡ r`, `Xₜ` lies left of the middle link
  have P0 : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, p.1 < (stage t).m := by
    intro t hts ht
    have hmid : Disjoint ((stage t).φ '' slink (stage t).m) X := by
      have := hn₁ t (le_trans (le_max_left _ _) hts)
      rw [ht, add_sub_cancel_left] at this
      exact this
    have hpt : pt (base planeHomeomorph) r ∈ (stage t).φ '' slink 0 := by
      have := pt_mem_dlink r t
      rw [ht, sub_self] at this
      exact this
    obtain ⟨p₀, hp₀s, hp₀e⟩ := hpt
    have hLm := (stage t).lt
    have hp₀ : p₀ ∈ pre X t := ⟨slink_subset_rect (by omega) hp₀s, by rw [hp₀e]; exact hr⟩
    have hm1 : (1 : ℝ) ≤ (stage t).m := by exact_mod_cast (stage t).one_le
    rcases split_pre hXc hXp hXI t (A := {p | p.1 ≤ (stage t).m})
        (B := {p | ((stage t).m : ℝ) + 1 ≤ p.1})
        (isClosed_le continuous_fst continuous_const)
        (isClosed_le continuous_const continuous_fst)
        (fun p hp => by
          rcases off_link hmid hp with h | h
          exacts [Or.inl h.le, Or.inr h.le])
        (fun p _ (h1 : p.1 ≤ (stage t).m) (h2 : ((stage t).m : ℝ) + 1 ≤ p.1) => by linarith)
        with h | h
    · intro p hp
      rcases off_link hmid hp with h' | h'
      · exact h'
      · have : p.1 ≤ (stage t).m := h p hp
        linarith
    · exfalso
      have h1 : ((stage t).m : ℝ) + 1 ≤ p₀.1 := h p₀ hp₀
      have h2 := hp₀s.1.2
      simp only [Nat.cast_zero, zero_add] at h2
      linarith
  -- three steps back, over the left run
  have pull3 : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, p.1 ∈ Icc (1 : ℝ) (stage t).m →
      ∃ p' ∈ pre X (t + 1 + 1 + 1), p'.1 ∈ Icc (1 : ℝ) (stage (t + 1 + 1 + 1)).m ∧
        p'.2 = (numN (base planeHomeomorph) (t + 1 + 1 + 1) : ℝ) *
          (5 - (numN (base planeHomeomorph) (t + 1 + 1) : ℝ) *
            (5 - (numN (base planeHomeomorph) (t + 1) : ℝ) * p.2)) - 1 := by
    intro t hts ht p hp hp1
    have P3 := P0 (t + 1 + 1 + 1) (by omega) (cast_add_three ht)
    obtain ⟨p₁, hp₁, h₁⟩ := pullback_decode hXI hp (Or.inl hp1)
    rcases h₁ with ⟨hc, -, -⟩ | ⟨hx₁, hy₁⟩
    · linarith [hp1.2]
    obtain ⟨p₂, hp₂, h₂⟩ := pullback_decode hXI hp₁ (Or.inr hx₁)
    rcases h₂ with ⟨-, hx₂, -⟩ | ⟨hx₂, hy₂⟩
    · exfalso
      obtain ⟨p₃, hp₃, h₃⟩ := pullback_decode hXI hp₂ (Or.inl hx₂)
      rcases h₃ with ⟨hc, -, -⟩ | ⟨hx₃, -⟩
      · linarith [hx₂.2]
      · linarith [P3 p₃ hp₃, hx₃.1]
    · obtain ⟨p₃, hp₃, h₃⟩ := pullback_decode hXI hp₂ (Or.inr hx₂)
      rcases h₃ with ⟨-, hx₃, hy₃⟩ | ⟨hx₃, -⟩
      · exact ⟨p₃, hp₃, hx₃, by rw [hy₃, hy₂, hy₁]⟩
      · exfalso
        linarith [P3 p₃ hp₃, hx₃.1]
  -- heights over the left run differ by at most `216⁻ᵈ`
  have hgap : ∀ d : ℕ, ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, ∀ q ∈ pre X t,
      p.1 ∈ Icc (1 : ℝ) (stage t).m → q.1 ∈ Icc (1 : ℝ) (stage t).m →
      |p.2 - q.2| ≤ (1 / 216 : ℝ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro t _ _ p hp q hq _ _
      rw [pow_zero, abs_le]
      constructor <;> linarith [hp.1.2.1, hp.1.2.2, hq.1.2.1, hq.1.2.2]
    | succ d ih =>
      intro t hts ht p hp q hq hp1 hq1
      obtain ⟨p₃, hp₃, hp₃1, hp₃2⟩ := pull3 t hts ht p hp hp1
      obtain ⟨q₃, hq₃, hq₃1, hq₃2⟩ := pull3 t hts ht q hq hq1
      have key := ih (t + 1 + 1 + 1) (by omega) (cast_add_three ht) p₃ hp₃ q₃ hq₃ hp₃1 hq₃1
      rw [hp₃2, hq₃2] at key
      have h6 : ∀ n, (6 : ℝ) ≤ numN (base planeHomeomorph) n := fun n => by
        exact_mod_cast (nums_spec (base planeHomeomorph) n).1.six_le
      set a := (numN (base planeHomeomorph) (t + 1) : ℝ)
      set b := (numN (base planeHomeomorph) (t + 1 + 1) : ℝ)
      set c := (numN (base planeHomeomorph) (t + 1 + 1 + 1) : ℝ)
      have ha : (6 : ℝ) ≤ a := h6 _
      have hb : (6 : ℝ) ≤ b := h6 _
      have hc : (6 : ℝ) ≤ c := h6 _
      have e : c * (5 - b * (5 - a * p.2)) - 1 - (c * (5 - b * (5 - a * q.2)) - 1) =
          a * b * c * (p.2 - q.2) := by ring
      have hab : (36 : ℝ) ≤ a * b := by nlinarith
      have h216 : (216 : ℝ) ≤ a * b * c := by nlinarith
      rw [e, abs_mul, abs_of_pos (by linarith)] at key
      have := mul_le_mul_of_nonneg_right h216 (abs_nonneg (p.2 - q.2))
      rw [pow_succ]
      linarith
  have same : ∀ t, s₀ ≤ t → (t : Fin 3) = r → ∀ p ∈ pre X t, ∀ q ∈ pre X t,
      p.1 ∈ Icc (1 : ℝ) (stage t).m → q.1 ∈ Icc (1 : ℝ) (stage t).m → p.2 = q.2 := by
    intro t hts ht p hp q hq hp1 hq1
    by_contra hne
    have hpos : 0 < |p.2 - q.2| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 216 : ℝ) < 1 by norm_num)
    linarith [hgap d t hts ht p hp q hq hp1 hq1]
  -- a stage `t ≡ r` whose first link misses `W`
  obtain ⟨t, hts, ht⟩ := exists_stage_mod s₀ r
  have hW0 : Disjoint ((stage t).φ '' slink 0) (closure W.carrier) := by
    have := hn₂ t (le_trans (le_max_right _ _) hts)
    rw [ht, sub_self] at this
    exact this
  have hin : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc (1 : ℝ) (stage t).m := by
    intro p hp hpW
    refine ⟨?_, (P0 t hts ht p hp).le⟩
    by_contra h1
    push Not at h1
    exact disjoint_left.1 hW0
      ⟨p, ⟨⟨by simpa using hp.1.1.1, by simpa using h1.le⟩, hp.1.2⟩, rfl⟩ (subset_closure hpW)
  by_cases hne : ∃ p ∈ pre X t, (stage t).φ p ∈ W.carrier
  · obtain ⟨p₀, hp₀, hp₀W⟩ := hne
    have hp₀1 := hin p₀ hp₀ hp₀W
    refine ⟨t, 1, (stage t).m, p₀.2, fun x hx => ?_, fun p hp hpW =>
      ⟨hin p hp hpW, same t hts ht p hp p₀ hp₀ (hin p hp hpW) hp₀1⟩⟩
    exact Islice_indep _ (x := p₀.1) (y := p₀.2) (Or.inl ⟨hp₀1, hx⟩) (pre_subset_Islice hXI hp₀)
  · push Not at hne
    exact ⟨t, 1, 0, 0, fun x hx => absurd (hx.1.trans hx.2) (by norm_num),
      fun p hp hpW => absurd hpW (hne p hp)⟩

/-! ### Conclusion -/

/-- A horizontal segment of `I` meets a section in countably many components. -/
theorem cover_of_line {X : Set E} (hXI : X ⊆ Q.I) (W : Section Q) {t : ℕ} {c e y : ℝ}
    (hline : ∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1))
    (hpt : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by
  set g : ℝ → E := fun x => (stage t).φ (x, y) with hg
  have hgc : ContinuousOn g (Icc c e) :=
    (stage t).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => Islice_subset_rect _ _ (hline x hx)
  have hgI : g '' Icc c e ⊆ Q.I := by
    rintro _ ⟨x, hx, rfl⟩
    rw [I_eq t]
    exact mem_image_of_mem _ (hline x hx)
  obtain ⟨T, hTc, hTW, hT⟩ := exists_countable_cover hgc hgI (isOpen_interior (s := W.links))
  refine ⟨T, hTc, hTW, ?_⟩
  rintro z ⟨hzX, hzW⟩
  obtain ⟨p, hp, rfl⟩ := I_subset_image t (hXI hzX)
  obtain ⟨hpx, hpy⟩ := hpt p ⟨hp, hzX⟩ hzW
  have hgp : g p.1 = (stage t).φ p := by
    simp only [hg]
    rw [← hpy]
  obtain ⟨w, hwT, hw⟩ := hT p.1 hpx (by rw [hgp]; exact hzW.2)
  rw [hgp] at hw
  exact mem_iUnion₂.2 ⟨w, hwT, hw⟩

/-- **From the proof of 1.5 (b).** A proper subcontinuum of `I` meets a section in countably
many of its components. -/
theorem countable_components {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X)
    (hXI : X ⊆ Q.I) (hne : X ≠ Q.I) (W : Section Q) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by
  suffices h : ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y by
    obtain ⟨t, c, e, y, h1, h2⟩ := h
    exact cover_of_line hXI W h1 h2
  by_cases hbad : ∀ r : Fin 3, pt (base planeHomeomorph) r ∉ X
  · exact line_of_no_bad hXc hXp hXI W hbad
  · push Not at hbad
    obtain ⟨r, hr⟩ := hbad
    by_cases hr1 : pt (base planeHomeomorph) (r + 1) ∈ X
    · refine (not_two_bad hXc hXp hXI hne hr1 ?_).elim
      rwa [show r + 1 + 2 = r by fin_cases r <;> rfl]
    · exact line_of_one_bad hXc hXp hXI W hr hr1

/-- **1.5 (b).** The intersection of a composant of `I` and a section `U` lies in the union of
countably many components of `U`. -/
theorem composant_inter_section (p : E) (U : Section Q) :
    ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧
      (∀ J ∈ 𝒞, ∃ x ∈ U.carrier, J = connectedComponentIn U.carrier x) ∧
      composant Q.I p ∩ U.carrier ⊆ ⋃₀ 𝒞 := by
  have : Nonempty Q.I := ⟨⟨Q.a, Q.abc_mem_I.1⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Q.I
  set q : ℕ → E := fun n => (u n : E) with hq
  have hqd : Q.I ⊆ closure (range q) := by
    intro x hx
    exact map_mem_closure continuous_subtype_val (hu ⟨x, hx⟩) (by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩)
  have hpiece : ∀ m n : ℕ, ∃ T : Set E, T.Countable ∧ T ⊆ U.carrier ∧
      piece Q.I (q m) (1 / ((n : ℝ) + 1)) p ∩ U.carrier ⊆
        ⋃ z ∈ T, connectedComponentIn U.carrier z := by
    intro m n
    have hsub : piece Q.I (q m) (1 / ((n : ℝ) + 1)) p ⊆ Q.I \ ball (q m) (1 / ((n : ℝ) + 1)) :=
      closure_minimal (connectedComponentIn_subset _ _)
        (Q.isCompact_I.isClosed.sdiff isOpen_ball)
    refine countable_components isClosed_closure isPreconnected_connectedComponentIn.closure
      (hsub.trans sdiff_subset) ?_ U
    intro h
    have hqm : q m ∈ Q.I := (u m).2
    rw [← h] at hqm
    exact (hsub hqm).2 (mem_ball_self (by positivity))
  choose T hTc hTU hT using hpiece
  refine ⟨⋃ m, ⋃ n, (fun z => connectedComponentIn U.carrier z) '' T m n,
    countable_iUnion fun m => countable_iUnion fun n => (hTc m n).image _, ?_, ?_⟩
  · intro J hJ
    obtain ⟨m, n, z, hz, rfl⟩ : ∃ m n, ∃ z ∈ T m n, connectedComponentIn U.carrier z = J := by
      simpa only [mem_iUnion, mem_image] using hJ
    exact ⟨z, hTU m n hz, rfl⟩
  · rintro x ⟨hxK, hxU⟩
    obtain ⟨m, n, hx⟩ := mem_iUnion₂.1 (composant_subset_iUnion_piece q hqd p hxK)
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT m n ⟨hx, hxU⟩)
    exact ⟨_, mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨n, mem_image_of_mem _ hz⟩⟩, hxz⟩

end Plane

end

end Erdos910.Rudin
