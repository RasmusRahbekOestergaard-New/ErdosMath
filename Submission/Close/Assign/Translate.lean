import Submission.Close.Assign.Cover

/-! A single spare coordinate indexes translations of the entire
address pair. All points are covered with at most 512 translations
per bit of the address space. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Draw
open Finset

variable {X Y : Type}

theorem half (n k : ℕ) (h : n ≤ k*512) :
    2*(n-k)^512 ≤ n^512 := by
  have e : (n-k)*512 ≤ n*511 := by omega
  have b : 2*(511:ℕ)^512 ≤ 512^512 := by decide
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (512:ℕ)^512 from pow_pos (by decide) _)
  calc
    _ = 2*((n-k)*512)^512 := by rw [mul_pow,mul_assoc]
    _ ≤ 2*(n*511)^512 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = n^512*(2*511^512) := by rw [mul_pow,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ b

theorem decay {n k j : ℕ} (hn : 0 < n) (h : n ≤ k*512) (hj : n < 2^j) :
    n*(n-k)^(512*j) < n^(512*j) := by
  have hpow : 2^j*(n-k)^(512*j) ≤ n^(512*j) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (half n k h) j
  by_cases z : (n-k)^(512*j) = 0
  · rw [z,mul_zero]
    exact pow_pos hn _
  exact (Nat.mul_lt_mul_of_pos_right hj (Nat.pos_of_ne_zero z)).trans_le hpow

variable [AddCommGroup X] [Fintype X] [Fintype Y]

def miss (U : Finset X) (x : X) : Finset X := Uᶜ.image (fun u => x-u)

theorem miss_mem (U : Finset X) (x y : X) : y ∈ miss U x ↔ x-y ∉ U := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rw [sub_sub_cancel]
    exact mem_compl.mp hz
  · intro h
    exact mem_image.mpr ⟨_,mem_compl.mpr h,sub_sub_cancel x y⟩

theorem miss_size (U : Finset X) (x : X) :
    (miss U x).card = Fintype.card X - U.card := by
  have e : Function.Injective (fun u => x-u) := by
    intro u v h
    simpa only [sub_sub_cancel] using congrArg (fun z => x-z) h
  rw [miss,card_image_of_injective _ e,card_compl]

def misses (Y : Type) [Fintype Y] (U : Finset X) (x : X) : Finset (Y → X) :=
  Fintype.piFinset (fun _ => miss U x)

theorem translates (U : Finset X) {j : ℕ} (h : Fintype.card X ≤ U.card*512)
    (hj : Fintype.card X < 2^j) (hy : Fintype.card Y = 512*j) :
    ∃ d : Y → X, ∀ x, ∃ i, x - d i ∈ U := by
  let s := univ.biUnion (misses Y U)
  have w : s.card < Fintype.card (Y → X) := by
    apply lt_of_le_of_lt card_biUnion_le
    simp only [misses,Fintype.card_piFinset,miss_size,prod_const,card_univ,
      sum_const,smul_eq_mul,Fintype.card_fun,hy]
    exact decay Fintype.card_pos h hj
  by_contra! no
  have sub : (univ : Finset (Y → X)) ⊆ s := by
    intro d _
    obtain ⟨x,hx⟩ := no d
    exact mem_biUnion.mpr ⟨x,mem_univ _,
      Fintype.mem_piFinset.mpr fun i => (miss_mem U x _).mpr (hx i)⟩
  exact (not_le.mpr w) (by simpa only [card_univ] using card_le_card sub)

end Close.Draw
