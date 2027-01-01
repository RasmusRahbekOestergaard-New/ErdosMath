import Submission.Close.Flags.Chain

/-! A single chain controls any fixed finite family of nonnegative
charges. Strict rejection at a multiple of the mean works for zero
charges, and needs no rational normalization of the test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Flags
open Close.Output BOne.Flag Finset

section Average
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty I] [Nonempty A]

theorem reject {f : A → ℕ} {m b : ℕ} (h : ∑ a, f a ≤ Fintype.card A * b) :
    m * (univ.filter (fun a => m*b < f a)).card < Fintype.card A := by
  let bad := univ.filter (fun a => m*b < f a)
  by_contra! failed
  have ne : bad.Nonempty := by
    apply card_pos.mp
    by_contra! small
    have z : bad.card = 0 := Nat.eq_zero_of_le_zero small
    change Fintype.card A ≤ m * bad.card at failed
    rw [z,mul_zero] at failed
    exact (not_le.mpr Fintype.card_pos) failed
  have e : ∑ _ ∈ bad, m*b < ∑ a ∈ bad, f a :=
    sum_lt_sum_of_nonempty ne (fun i hi => (mem_filter.mp hi).2)
  have le : ∑ a ∈ bad, f a ≤ ∑ a, f a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm bad.card] at e
  exact (not_le.mpr (e.trans_le (le.trans h))) (Nat.mul_le_mul_right _ failed)

theorem simultaneous (f : I → A → ℕ) (b : I → ℕ)
    (h : ∀ i, ∑ a, f i a ≤ Fintype.card A * b i) :
    ∃ a, ∀ i, f i a ≤ Fintype.card I * b i := by
  let wrong := fun i => univ.filter (fun a => Fintype.card I * b i < f i a)
  have fewer : Fintype.card I * (∑ i, (wrong i).card) <
      Fintype.card I * Fintype.card A := by
    rw [mul_sum]
    have e := sum_lt_sum_of_nonempty (show (univ : Finset I).Nonempty from univ_nonempty) (fun i _ =>
      reject (m := Fintype.card I) (h i))
    simpa only [sum_const,card_univ,smul_eq_mul] using e
  have small : (univ.biUnion wrong).card < (univ : Finset A).card := by
    rw [card_univ]
    refine lt_of_le_of_lt card_biUnion_le ?_
    exact lt_of_not_ge (fun e => (not_le.mpr fewer) (Nat.mul_le_mul_left _ e))
  obtain ⟨a,_,ok⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨a,fun i => le_of_not_gt (fun e =>
    ok (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩))⟩

end Average

variable {V I D : Type} [AddCommGroup V] [Fintype V] {J : ℕ}
    [Fintype I] [Nonempty I] [Fintype D]

/-- The key of a batch may repeat. In particular, all exceptional
batches can use the zero key. -/
def price (J : ℕ) (w : D → ℕ) (key : D → Grid V J)
    (gen : ℕ → AddSubgroup (Grid V J)) :=
  ∑ t, w t * Fintype.card V ^ Face.Kernel.credit J (Close.Color.level gen J (key t))

theorem mean {K : Type} [Field K] [Module K V] [Fintype (Change K V J)]
    (hv : 3 ≤ Fintype.card V) (hj : 0 < J) (w : D → ℕ) (key : D → Grid V J) :
    (∑ a : Change K V J, price J w key (steps a)) ≤
      Fintype.card (Change K V J) * ((J+2) * ∑ t, w t) := by
  unfold price
  rw [sum_comm,← mul_assoc,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_sum,mul_comm (w t)]
  simp_rw [weight]
  exact Nat.mul_le_mul_right _ (mean_mass (K := K) hv hj _)

theorem choose (K : Type) [Field K] [Module K V]
    (hv : 3 ≤ Fintype.card V) (hj : 0 < J) (w : I → D → ℕ) (key : D → Grid V J) :
    ∃ gen : ℕ → AddSubgroup (Grid V J), Growth gen J (Fintype.card V) ∧
      ∀ i, price J (w i) key gen ≤ Fintype.card I * ((J+2) * ∑ t, w i t) := by
  letI : Fintype (Change K V J) := allAut K (Grid V J)
  letI : Nonempty (Change K V J) := ⟨LinearEquiv.refl K _⟩
  obtain ⟨a,e⟩ := simultaneous (fun i (a : Change K V J) => price J (w i) key (steps a))
    (fun i => (J+2) * ∑ t, w i t) (fun i => mean (K := K) hv hj (w i) key)
  exact ⟨steps a,enough a,e⟩

end Close.Flags
