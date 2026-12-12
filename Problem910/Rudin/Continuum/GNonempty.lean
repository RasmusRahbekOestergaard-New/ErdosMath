import Rudin.Continuum.Chart
import Rudin.Continuum.Sections

/-!
# 1.5 (a): `G(S)` is not empty

The three special points lie in the interiors of the first, the middle and the last link of every
chain (`bad_interior`), so they lie in no other link, and any block of links inside the right run
of a chain is a section (`mkSection`).

Let `S` separate `I`, with `I \ S ⊆ O₁ ∪ O₂` and points `p ∈ O₁ \ S`, `q ∈ O₂ \ S`. Take a stage
`n` whose links are so small that a link containing `p` lies in `O₁ \ S` and a link containing
`q` lies in `O₂ \ S`. In the next stage the returning lane runs back over the whole of stage `n`,
so its right run has a link inside the link of `p` and a link inside the link of `q`
(`exists_lane_link`). The links strictly between them form a section with one end near `p` and
the other near `q`; such a section is in `G(S)` (`mem_G_of_ends`).
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem link_eq (k l : ℕ) : (Q.Γ k).link l = (stage k).φ '' slink l := rfl

/-- A point in the interior of a link lies in no other link. -/
theorem eq_of_mem_interior_link {k l l' : ℕ} (hl : l < (stage k).L) (hl' : l' < (stage k).L)
    {z : E} (hz : z ∈ interior ((Q.Γ k).link l)) (hz' : z ∈ (Q.Γ k).link l') : l' = l := by
  by_contra hne
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := interior_subset hz
  obtain ⟨⟨x', y'⟩, hxy', he⟩ := hz'
  have := (stage k).emb.inj (slink_subset_rect hl' hxy') (slink_subset_rect hl hxy) he
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hL : ((l : ℝ) + 1 ≤ (stage k).L) := by exact_mod_cast hl
  have hL' : ((l' : ℝ) + 1 ≤ (stage k).L) := by exact_mod_cast hl'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hxy
  obtain ⟨⟨h1', h2'⟩, -⟩ := hxy'
  apply Emb.not_mem_interior_image (stage k).emb (slink_subset_rect hl)
    (slink_subset_rect hl ⟨⟨h1, h2⟩, h3, h4⟩) ?_ hz
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  rcases lt_or_gt_of_ne hne with h | h
  · -- `l' < l`: the point is on the left edge of link `l`
    have h' : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
    have hx : x' = l := le_antisymm (by linarith) h1
    have hl1 : (1 : ℝ) ≤ l := by linarith [(Nat.cast_nonneg l' : (0 : ℝ) ≤ l')]
    refine ⟨(x' - δ, y'), ⟨⟨by linarith, by linarith⟩, h3, h4⟩, fun hm => ?_, ?_⟩
    · linarith [hm.1.1]
    · rw [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact max_lt hδε hε
  · -- `l < l'`: the point is on the right edge of link `l`
    have h' : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
    have hx : x' = l + 1 := le_antisymm h2 (by linarith)
    refine ⟨(x' + δ, y'), ⟨⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)], by linarith⟩,
      h3, h4⟩, fun hm => ?_, ?_⟩
    · linarith [hm.1.2]
    · rw [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hδ]
      exact max_lt hδε hε

open Fin.CommRing in
/-- The special points lie in the interiors of the first, middle and last links. -/
theorem bad_interior (k : ℕ) (r : Fin 3) :
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link 0) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link (stage k).m) ∨
    pt (base planeHomeomorph) r ∈ interior ((Q.Γ k).link ((stage k).L - 1)) := by
  have h := pt_mem (base planeHomeomorph) r k
  generalize r - (k : Fin 3) = r' at h
  fin_cases r'
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem pt_not_mem_link (k : ℕ) (r : Fin 3) {l : ℕ} (h1 : 1 ≤ l) (hm : l ≠ (stage k).m)
    (hL : l + 1 < (stage k).L) : pt (base planeHomeomorph) r ∉ (Q.Γ k).link l := by
  intro hz
  have hmL := (stage k).lt
  rcases bad_interior k r with h | h | h
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega
  · have := eq_of_mem_interior_link (by omega) (by omega) h hz; omega

/-- A block of links in the right run of a chain is a section. -/
def mkSection (k i j : ℕ) (hi : (stage k).m < i) (hij : i ≤ j) (hj : j + 1 < (stage k).L) :
    Section Q where
  k := k
  i := i
  j := j
  one_le_i := by omega
  i_le_j := hij
  j_lt := hj
  nobad l hl1 hl2 :=
    ⟨pt_not_mem_link k 0 (by omega) (by omega) (by omega),
      pt_not_mem_link k 1 (by omega) (by omega) (by omega),
      pt_not_mem_link k 2 (by omega) (by omega) (by omega)⟩

/-- A section whose two ends lie in two disjoint open sets covering `I \ S`, away from `S`, is
in `G(S)`. -/
theorem mem_G_of_ends {S O₁ O₂ : Set E} (hSc : IsClosed S) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hd : Disjoint O₁ O₂) (hcov : Q.I \ S ⊆ O₁ ∪ O₂) {W : Section Q} (h₀ : W.end₀ ⊆ O₁ \ S)
    (h₁ : W.end₁ ⊆ O₂ \ S) : W ∈ Q.G S := by
  have hclos : ∀ {O : Set E}, IsOpen O → ∀ z ∈ closure W.carrier, z ∈ O \ S →
      z ∈ closure ((W.carrier \ S) ∩ O) := by
    intro O hO z hz hzO
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨w, ⟨⟨hwo, hwO⟩, hwS⟩, hwW⟩ :=
      hz (o ∩ O ∩ Sᶜ) ((ho.inter hO).inter hSc.isOpen_compl) ⟨⟨hzo, hzO.1⟩, hzO.2⟩
    exact ⟨w, hwo, ⟨hwW, hwS⟩, hwO⟩
  refine ⟨?_, (W.carrier \ S) ∩ O₁, (W.carrier \ S) ∩ O₂, ?_,
    hd.mono inter_subset_right inter_subset_right,
    ⟨interior W.links ∩ Sᶜ ∩ O₁, (isOpen_interior.inter hSc.isOpen_compl).inter hO₁, ?_⟩,
    ⟨interior W.links ∩ Sᶜ ∩ O₂, (isOpen_interior.inter hSc.isOpen_compl).inter hO₂, ?_⟩,
    fun z hz => hclos hO₁ z hz.1.1 (h₀ hz),
    fun z hz => hclos hO₂ z hz.1.1 (h₁ hz)⟩
  · rw [Set.disjoint_left]
    rintro z hzS (hz | hz)
    · exact (h₀ hz).2 hzS
    · exact (h₁ hz).2 hzS
  · ext w
    constructor
    · intro hw
      rcases hcov ⟨hw.1.1, hw.2⟩ with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (h | h)
      exacts [h.1, h.1]
  · ext w
    simp only [RudinSeq.Section.carrier, mem_inter_iff, mem_sdiff, mem_compl_iff]
    tauto
  · ext w
    simp only [RudinSeq.Section.carrier, mem_inter_iff, mem_sdiff, mem_compl_iff]
    tauto

/-- The returning lane of stage `n + 1` has, in its right run, a link inside any given link `ℓ`
of stage `n`; it is link `u + 2k - ℓN - 1` or `u + 2k - ℓN`. -/
theorem exists_lane_link (n ℓ : ℕ) (hℓ : ℓ < (stage n).L) :
    ∃ A, (stage (n + 1)).m + 1 ≤ A ∧ A < (stage (n + 1)).L ∧
      (Q.Γ (n + 1)).link A ⊆ (Q.Γ n).link ℓ ∧
      numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) ≤
        A + ℓ * numN (base planeHomeomorph) (n + 1) + 1 ∧
      A + ℓ * numN (base planeHomeomorph) (n + 1) ≤
        numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) := by
  obtain ⟨hn, hM⟩ := nums_spec (base planeHomeomorph) (n + 1)
  have hL' : (stage (n + 1)).L = numU (base planeHomeomorph) (n + 1) +
      2 * numK (base planeHomeomorph) (n + 1) := hn.hL'
  have hm' : (stage (n + 1)).m = numK (base planeHomeomorph) (n + 1) := hn.hm'
  have hφ : (stage (n + 1)).φ = (stage n).φ ∘ stepOf (base planeHomeomorph) (n + 1) :=
    φ_succ _ (n + 1)
  simp only [hL', hm', link_eq, hφ, image_comp]
  have hmL : (stage n).m + 2 ≤ (stage n).L := (stage n).lt
  have hℓ' : ℓ < (stages (base planeHomeomorph) (n + 1)).L := hℓ
  have hmL' : (stages (base planeHomeomorph) (n + 1)).m + 2 ≤
      (stages (base planeHomeomorph) (n + 1)).L := hmL
  generalize numN (base planeHomeomorph) (n + 1) = N at hn hM ⊢
  generalize numU (base planeHomeomorph) (n + 1) = u at hn hM ⊢
  generalize numK (base planeHomeomorph) (n + 1) = k at hn hM ⊢
  generalize (stages (base planeHomeomorph) (n + 1)).L = L at hn hℓ' hmL' ⊢
  generalize (stages (base planeHomeomorph) (n + 1)).m = m at hn hmL' ⊢
  obtain ⟨hu, hk⟩ := hn.nat
  have hN := hn.six_le
  have hN0 : (0 : ℝ) < N := hn.N_pos
  have huR : (u : ℝ) = m * N + 1 := hn.hu
  have hkR : (k : ℝ) = ((L : ℝ) - 1 - m) * N := hn.hk
  have hm3 := Nat.mul_le_mul_right N (show ℓ + 1 ≤ L by omega)
  simp only [Nat.succ_mul] at hm3
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : (u : ℝ) + k = L * N - N + 1 := by rw [huR, hkR]; ring
  have hm5 := Nat.mul_le_mul_right N hmL'
  simp only [Nat.add_mul] at hm5
  -- the image of a link of the lane is in link `ℓ`, given its first coordinates
  have key : ∀ A : ℕ, (k : ℝ) + 1 ≤ A → (ℓ : ℝ) * N ≤ u + 2 * k - A →
      (u : ℝ) + 2 * k + 1 - A ≤ (ℓ + 1) * N →
      stepOf (base planeHomeomorph) (n + 1) '' slink A ⊆ slink ℓ := by
    rintro A hA h1 h2 _ ⟨p, hp, rfl⟩
    rw [hM, stepMap_of_ge (by linarith [hp.1.1])]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hN0]; linarith [hp.1.2]
    · rw [div_le_iff₀ hN0]; linarith [hp.1.1]
    · exact div_nonneg (by linarith [hp.2.2]) hN0.le
    · rw [div_le_iff₀ hN0]
      have : (6 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [hp.2.1]
  by_cases hlast : ℓ + 1 = L
  · have hlN : ℓ * N + N = L * N := by rw [← hlast, Nat.succ_mul]
    have hlNR : (ℓ : ℝ) * N + N = L * N := by exact_mod_cast hlN
    refine ⟨k + 1, le_rfl, by omega, image_mono (key _ (by push_cast; linarith) ?_ ?_), by omega,
      by omega⟩
    · push_cast; linarith
    · push_cast; linarith
  · have hle : ℓ * N + 1 ≤ u + 2 * k := by omega
    have hcast : ((u + 2 * k - ℓ * N - 1 : ℕ) : ℝ) = u + 2 * k - ℓ * N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hm4 := Nat.mul_le_mul_right N (show ℓ + 2 ≤ L by omega)
    simp only [Nat.succ_mul] at hm4
    have hm4R : (ℓ : ℝ) * N + N + N ≤ L * N := by exact_mod_cast hm4
    refine ⟨u + 2 * k - ℓ * N - 1, by omega, by omega, image_mono (key _ ?_ ?_ ?_), by omega,
      by omega⟩
    · rw [hcast]; linarith
    · rw [hcast]; linarith
    · rw [hcast]; linarith

/-- **1.5 (a).** If `S` is a separating set, then `G(S)` is not empty. -/
theorem G_nonempty {S : Set E} (hS : IsSeparator Q.I S) : (Q.G S).Nonempty := by
  obtain ⟨hSc, -, O₁, O₂, hO₁, hO₂, hd, hcov, ⟨p, ⟨hpI, hpS⟩, hpO⟩, ⟨q, ⟨hqI, hqS⟩, hqO⟩⟩ := hS
  obtain ⟨δp, hδp, hbp⟩ := Metric.isOpen_iff.1 (hO₁.inter hSc.isOpen_compl) p ⟨hpO, hpS⟩
  obtain ⟨δq, hδq, hbq⟩ := Metric.isOpen_iff.1 (hO₂.inter hSc.isOpen_compl) q ⟨hqO, hqS⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδp hδq)
  have hsmall : ∀ {z : E} {ℓ : ℕ}, ℓ < (Q.Γ n).len → z ∈ (Q.Γ n).link ℓ →
      (Q.Γ n).link ℓ ⊆ ball z (min δp δq) := fun hℓ hz w hw => by
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_le_diam_of_mem ((Q.Γ n).isCompact_link hℓ).isBounded hw hz)
      (lt_trans (Q.diam_lt n _ hℓ) hn)
  obtain ⟨ℓp, hℓp, hpℓ⟩ := mem_iUnion₂.1 (mem_iInter.1 hpI n)
  obtain ⟨ℓq, hℓq, hqℓ⟩ := mem_iUnion₂.1 (mem_iInter.1 hqI n)
  have hLp : (Q.Γ n).link ℓp ⊆ O₁ \ S := fun w hw =>
    hbp (ball_subset_ball (min_le_left _ _) (hsmall hℓp hpℓ hw))
  have hLq : (Q.Γ n).link ℓq ⊆ O₂ \ S := fun w hw =>
    hbq (ball_subset_ball (min_le_right _ _) (hsmall hℓq hqℓ hw))
  have hne : ℓp ≠ ℓq := by
    rintro rfl
    exact Set.disjoint_left.1 hd (hLp hqℓ).1 hqO
  obtain ⟨Ap, hAp1, hAp2, hAp3, hAp4, hAp5⟩ := exists_lane_link n ℓp hℓp
  obtain ⟨Aq, hAq1, hAq2, hAq3, hAq4, hAq5⟩ := exists_lane_link n ℓq hℓq
  have hN := (nums_spec (base planeHomeomorph) (n + 1)).1.six_le
  generalize numN (base planeHomeomorph) (n + 1) = N at hAp4 hAp5 hAq4 hAq5 hN
  generalize numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) = T
    at hAp4 hAp5 hAq4 hAq5
  -- a section between two lane links whose links lie in the two sides
  have build : ∀ {A B : ℕ} {P₁ P₂ : Set E}, IsOpen P₁ → IsOpen P₂ → Disjoint P₁ P₂ →
      Q.I \ S ⊆ P₁ ∪ P₂ → (stage (n + 1)).m + 1 ≤ A → A + 2 ≤ B → B < (stage (n + 1)).L →
      (Q.Γ (n + 1)).link A ⊆ P₁ \ S → (Q.Γ (n + 1)).link B ⊆ P₂ \ S → (Q.G S).Nonempty := by
    intro A B P₁ P₂ hP₁ hP₂ hP hPc hA hAB hB hlA hlB
    refine ⟨mkSection (n + 1) (A + 1) (B - 1) (by omega) (by omega) (by omega),
      mem_G_of_ends hSc hP₁ hP₂ hP hPc (fun z hz => hlA ?_) (fun z hz => hlB ?_)⟩
    · have := hz.2
      simpa [mkSection] using this
    · have := hz.2
      have hB1 : B - 1 + 1 = B := by omega
      simpa [mkSection, hB1] using this
  rcases lt_or_gt_of_ne hne with h | h
  · -- `ℓp < ℓq`, so the lane link of `q` comes first
    have := Nat.mul_le_mul_right N (show ℓp + 1 ≤ ℓq by omega)
    simp only [Nat.succ_mul] at this
    exact build hO₂ hO₁ hd.symm (by rw [union_comm]; exact hcov) hAq1 (by omega) hAp2
      (hAq3.trans hLq) (hAp3.trans hLp)
  · have := Nat.mul_le_mul_right N (show ℓq + 1 ≤ ℓp by omega)
    simp only [Nat.succ_mul] at this
    exact build hO₁ hO₂ hd hcov hAp1 (by omega) hAq2 (hAp3.trans hLp) (hAq3.trans hLq)

end Plane

end

end Erdos910.Rudin
