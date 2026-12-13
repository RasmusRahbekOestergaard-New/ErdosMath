import AugmentedRank.Basic

/-!
# The augmented rank and the rounding lemma (Lemma 2.1 and Corollary 2.2)
-/

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The column `(aⱼ mod 2, 1) ∈ 𝔽₂^{n+1}` of a square-free generator with support `e`; the extra
coordinate `none` is the appended row of ones. -/
def augCol (e : Finset (Fin n)) : Option (Fin n) → ZMod 2
  | none => 1
  | some i => if i ∈ e then 1 else 0

variable (E : Finset (Finset (Fin n)))

/-- The augmented matrix `Ã`: the exponent matrix of the generators reduced mod 2, with a row of
ones appended (rows indexed by `Option (Fin n)`, the extra row being `none`). -/
def augMatrix : Matrix (Option (Fin n)) E (ZMod 2) := fun r e => augCol e.1 r

/-- `r(I) = rank_{𝔽₂} Ã`. -/
noncomputable def augRank : ℕ := (augMatrix E).rank

/-- `N(I) = ⌈r(I)/2⌉`. -/
noncomputable def bound : ℕ := (augRank E + 1) / 2

variable {E}

lemma one_le_sum_ind {C e : Finset (Fin n)} (hC : IsCover E C) (he : e ∈ E) :
    1 ≤ ∑ i ∈ C, ind e i := by
  obtain ⟨i, hie, hiC⟩ := hC e he
  exact (show 1 ≤ ind e i by simp [ind, hie]).trans
    (single_le_sum (f := fun i => ind e i) (fun _ _ => Nat.zero_le _) hiC)

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- More than `r(I)` columns of `Ã` (repetitions allowed) are linearly dependent over `𝔽₂`, so a
nonempty subfamily sums to zero: it has even size and its exponent vectors sum to an even vector. -/
lemma exists_even_subfamily {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E)
    (T : Finset ι) (hT : augRank E < T.card) :
    ∃ S ⊆ T, S.Nonempty ∧ Even S.card ∧ ∀ i, Even (∑ j ∈ S, ind (f j) i) := by
  classical
  set v : ι → Option (Fin n) → ZMod 2 := fun j => augCol (f j) with hv
  have hnot : ¬ LinearIndepOn (ZMod 2) v (T : Set ι) := by
    intro hli
    have hli' : LinearIndependent (ZMod 2) (fun x : (T : Set ι) => v x) := hli
    have h1 := finrank_span_eq_card hli'
    have h2 : Submodule.span (ZMod 2) (Set.range fun x : (T : Set ι) => v x) ≤
        Submodule.span (ZMod 2) (Set.range (augMatrix E).col) := by
      apply Submodule.span_mono
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨f x, hf x⟩, rfl⟩
    have h3 := Submodule.finrank_mono h2
    rw [h1, ← Matrix.rank_eq_finrank_span_cols] at h3
    have h4 : Fintype.card (T : Set ι) = T.card := by simp
    unfold augRank at hT
    omega
  rw [linearIndepOn_finset_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg, j₀, hj₀T, hj₀⟩ := hnot
  set S := T.filter fun j => g j ≠ 0 with hS
  have hsum : ∑ j ∈ S, v j = 0 := by
    rw [← hg, hS, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases zmod2_cases (g j) with h | h <;> simp [h]
  refine ⟨S, filter_subset _ _, ⟨j₀, mem_filter.2 ⟨hj₀T, hj₀⟩⟩, ?_, fun i => ?_⟩
  · have := congrFun hsum none
    simp only [Finset.sum_apply, hv, augCol, sum_const, nsmul_eq_mul, mul_one,
      Pi.zero_apply] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  · have := congrFun hsum (some i)
    simp only [Finset.sum_apply, hv, augCol, Pi.zero_apply] at this
    rw [← ZMod.natCast_eq_zero_iff_even]
    push_cast [ind]
    simpa using this

/-- **Lemma 2.1 (rounding lemma).** Assume `I^t = I^(t)` for `1 ≤ t ≤ N(I)`. For any list of
`q` generators (given as `f` on a finite index set `T`, repetitions allowed) with exponent sum `v`,
`x^{H(v)} ∈ I^{⌈q/2⌉}`. -/
theorem rounding (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a)
    {ι : Type*} (f : ι → Finset (Fin n)) (hf : ∀ j, f j ∈ E) (T : Finset ι) :
    PowMem E ((T.card + 1) / 2) (half (∑ j ∈ T, ind (f j))) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  set q := T.card with hq
  set v := ∑ j ∈ T, ind (f j) with hv
  by_cases hs0 : (q + 1) / 2 = 0
  · rw [hs0]; exact powMem_zero _
  by_cases hsN : (q + 1) / 2 ≤ bound E
  · -- every minimal prime contains each generator, so `x^{H(v)} ∈ I^(s) = I^s`
    refine hyp _ (by omega) hsN _ fun C hC => ?_
    have hq' : q ≤ ∑ i ∈ C, v i := by
      have : ∑ i ∈ C, v i = ∑ j ∈ T, ∑ i ∈ C, ind (f j) i := by
        rw [hv]; simp only [Finset.sum_apply]; exact sum_comm
      rw [this, hq, card_eq_sum_ones]
      exact sum_le_sum fun j _ => one_le_sum_ind hC (hf j)
    have h2 : ∑ i ∈ C, v i ≤ 2 * ∑ i ∈ C, half v i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by unfold half; omega
    omega
  push Not at hsN
  have hTne : T.Nonempty := by
    rw [← card_pos]; omega
  rcases Nat.even_or_odd q with hev | hodd
  · -- `q` even: drop one generator
    obtain ⟨j₀, hj₀⟩ := hTne
    have hlt : T.erase j₀ ⊂ T := erase_ssubset hj₀
    have := ih _ hlt
    rw [card_erase_of_mem hj₀] at this
    have hq2 : (q - 1 + 1) / 2 = (q + 1) / 2 := by obtain ⟨k, hk⟩ := hev; omega
    rw [← hq, hq2] at this
    refine this.mono (half_mono ?_)
    rw [hv, ← sum_erase_add _ _ hj₀]
    exact le_add_of_nonneg_right (fun _ => Nat.zero_le _)
  · -- `q` odd and `q > r(I)`: split off an even subfamily
    have hr : augRank E < T.card := by
      unfold bound at hsN; obtain ⟨k, hk⟩ := hodd; omega
    obtain ⟨S, hST, hSne, hSev, hu⟩ := exists_even_subfamily f hf T hr
    have hSssub : S ⊂ T := by
      refine ssubset_of_subset_of_ne hST fun h => ?_
      rw [h] at hSev
      exact (Nat.not_even_iff_odd.2 hodd) hSev
    have hcomp : T \ S ⊂ T := sdiff_ssubset hST hSne
    have h₁ := ih S hSssub
    have h₂ := ih (T \ S) hcomp
    rw [card_sdiff_of_subset hST] at h₂
    have hsplit : v = ∑ j ∈ S, ind (f j) + ∑ j ∈ T \ S, ind (f j) := by
      rw [hv, add_comm, sum_sdiff hST]
    have hcard : (S.card + 1) / 2 + (T.card - S.card + 1) / 2 = (q + 1) / 2 := by
      obtain ⟨k, hk⟩ := hSev; obtain ⟨m, hm⟩ := hodd
      have := card_le_card hST; omega
    have hvec : half (∑ j ∈ S, ind (f j)) + half (∑ j ∈ T \ S, ind (f j)) = half v := by
      funext i
      have := hu i
      rw [hsplit]
      simp only [half, Pi.add_apply, Finset.sum_apply]
      obtain ⟨k, hk⟩ := this
      rw [hk]; omega
    rw [← hcard, ← hvec]
    exact h₁.add h₂

/-- **Corollary 2.2.** Under the hypothesis of Lemma 2.1, `x^{2a} ∈ I^{2q+1} ⇒ x^a ∈ I^{q+1}`. -/
theorem halving_of_hyp (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a) :
    Halving E := by
  classical
  intro q a h
  obtain ⟨P, hP, hc, hs⟩ := h
  have := rounding hyp (fun x : P => (x : Finset (Fin n))) (fun x => hP _ Multiset.coe_mem) univ
  rw [card_univ, Multiset.card_coe, hc,
    show (2 * q + 1 + 1) / 2 = q + 1 by omega] at this
  refine this.mono fun i => ?_
  have hsum : ∑ x : P, ind (x : Finset (Fin n)) = (P.map ind).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_univ P ind]
  have := hs i
  simp only [half, hsum, Pi.smul_apply, smul_eq_mul] at this ⊢
  omega

/-- **Theorem 1.1 (combinatorial form).** If `I^t = I^(t)` for `1 ≤ t ≤ N(I) = ⌈r(I)/2⌉`, then
`I^t = I^(t)` for every `t`. -/
theorem main (hyp : ∀ t, 1 ≤ t → t ≤ bound E → ∀ a, SymbMem E t a → PowMem E t a) :
    ∀ t a, SymbMem E t a → PowMem E t a :=
  fun t a h => (halving_of_hyp hyp).symbMem_imp_powMem a t h

lemma augRank_le_succ : augRank E ≤ n + 1 := by
  have := Matrix.rank_le_card_height (augMatrix E)
  simpa [augRank] using this

lemma augRank_le_card : augRank E ≤ E.card := by
  have := Matrix.rank_le_card_width (augMatrix E)
  simpa [augRank] using this

end AugmentedRank
