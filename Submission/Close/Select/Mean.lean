import Submission.Close.Score.Machine
import Submission.BOne.SelectLoop

/-! A simultaneous three-test choice with integer thresholds. The
constant 6 instead of 2 at each front row is absorbed by the fixed
base, and no division by a zero initial count occurs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset

variable {M I : Type} [Fintype M] {q b : ℕ} {f : M → ℕ}

def bad (q b : ℕ) (f : M → ℕ) := univ.filter (fun m => 6*b < f m*q)

theorem average (h : MeanBound q 1 b f) : ∑ m, f m*q ≤ 2 * Fintype.card M * b := by
  rw [← sum_mul]
  simpa only [MeanBound,mul_one] using h

theorem flag_mean (before : Prop) (after : M → Prop)
    (shrink : ∀ m, after m → before)
    (few : (univ.filter after).card * q ≤ 2 * Fintype.card M) :
    MeanBound q 1 (Close.Score.flag before) (fun m => Close.Score.flag (after m)) := by
  by_cases h : before
  · have sum : (∑ m, Close.Score.flag (after m)) = (univ.filter after).card := by
      simp only [Close.Score.flag,card_filter]
    rw [MeanBound,sum,Close.Score.flag,if_pos h,mul_one,mul_one]
    exact few
  · have nope : ∀ m, ¬after m := fun m t => h (shrink m t)
    simp [MeanBound,Close.Score.flag,nope,h]

variable [Nonempty M]

theorem third (h : MeanBound q 1 b f) : 3 * (bad q b f).card < Fintype.card M := by
  by_contra! fail
  have ne : (bad q b f).Nonempty := card_pos.mp (by
    have : 0 < Fintype.card M := Fintype.card_pos
    omega)
  have low : ∑ _m ∈ bad q b f, 6*b < ∑ m ∈ bad q b f, f m*q :=
    sum_lt_sum_of_nonempty ne (fun _ e => (mem_filter.mp e).2)
  have high : ∑ m ∈ bad q b f, f m*q ≤ ∑ m, f m*q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have z := (low.trans_le high).trans_le (average h)
  rw [sum_const,smul_eq_mul] at z
  exact (not_le.mpr z) (calc
    _ ≤ 2*(3*(bad q b f).card)*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fail)
    _ = _ := by ring)

theorem simultaneous {p y s d : ℕ} {a c t : M → ℕ}
    (u : MeanBound p 1 y a) (v : MeanBound p 1 s c) (w : MeanBound (p^2) 1 d t) :
    ∃ m, a m*p ≤ 6*y ∧ c m*p ≤ 6*s ∧ t m*p^2 ≤ 6*d := by
  let A := bad p y a
  let B := bad p s c
  let C := bad (p^2) d t
  have ha : 3*A.card < Fintype.card M := third u
  have hb : 3*B.card < Fintype.card M := third v
  have hc : 3*C.card < Fintype.card M := third w
  have count : (A ∪ B ∪ C).card < Fintype.card M := by
    have x := card_union_le A B
    have z := card_union_le (A ∪ B) C
    omega
  obtain ⟨m,_,hm⟩ := exists_mem_notMem_of_card_lt_card (show (A ∪ B ∪ C).card < (univ : Finset M).card by
    rwa [card_univ])
  exact ⟨m,le_of_not_gt (fun r => hm (mem_union_left _ (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _,r⟩)))),le_of_not_gt (fun r => hm
      (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,r⟩)))),
    le_of_not_gt (fun r => hm (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,r⟩)))⟩

theorem one_choice (h : MeanBound q 1 b f) : ∃ m, f m*q ≤ 2*b := by
  by_contra! fail
  have s := sum_lt_sum_of_nonempty (univ_nonempty (α := M))
    (f := fun _ => 2*b) (g := fun m => f m*q) (fun m _ => fail m)
  rw [sum_const,card_univ,smul_eq_mul] at s
  exact (not_le.mpr (s.trans_le (average h))) (by ring_nf; exact le_rfl)

theorem passes {p n : ℕ} [Fact p.Prime]
    (f : Index p n 2 → Bool) (h : ∃ i, f i = true) : f (BOne.MenuCode.pick f) = true := by
  unfold BOne.MenuCode.pick
  cases v : (order p n 2).find? f with
  | none =>
    obtain ⟨i,hi⟩ := h
    exact (List.find?_eq_none.mp v i (order_complete p n 2 i) hi).elim
  | some i => exact List.find?_some v

end Close.Choose
