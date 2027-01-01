import Submission.Close.Search.Scores

/-! A rectangular coefficient array with two forced indices. The
direct rank uses only one frequency, even when two transformed input
arrays contain it. The same verified rank input also accepts shorter
decompositions of arbitrary powers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Search
open Close.Color Close.Join Close.Score Close.Choose Word3
open Close.Tensor Finset

section Sparse
variable {P I J K V F O : Type}
    [Add V] [Fintype F] [Fintype I] [Fintype J] [Fintype K] [Fintype O] [Fintype V]
    (M : Block P I O J K V) (u : Transform V F)

def sharedFactors : Factors (F × I × J) (I × O) (F × K) ((F × I × J) × K) where
  left i a := if i.1 = a then 1 else 0
  out i o := if i.1.2.1 = o.1 then M.D u o.1 o.2 i.1.2.2 i.2 i.1.1 else 0
  right i b := if i.2 = b.2 then (if b.1 = i.1.1 then 1 else 0) else 0

theorem shared_identity : (sharedFactors M u).tensor = M.shared u := by
  funext a o b
  unfold Factors.tensor
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b.2]
    · by_cases e : a.2.1 = o.1 <;> by_cases f : b.1 = a.1 <;>
        simp [sharedFactors,Block.shared,e,f]
    · intro j ne
      simp [sharedFactors,ne]
  · intro j ne
    simp [sharedFactors,ne]

theorem shared_short : Short (M.shared u) (Fintype.card ((F × I × J) × K)) :=
  of_factors (sharedFactors M u) (shared_identity M u)

end Sparse

variable {P A E U W G O X Y : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    [AddCommGroup G] [Fintype G] [Fintype X] [Fintype Y]
    (M : Marking P A E U G O) {c : ℕ} (l J g : ℕ) (pos : 0 < c)
    (u : Transform (Ax l E × Ax l U) X) (v : Transform (Ax l W) Y)

abbrev core := (M.layout.localBlock l J (g+l+J) pos).shared u

def mainBase (c : ℕ) (W Y : Type) [Fintype W] [Fintype Y] [AddCommGroup W] (r : ℕ) :=
  max 2 (max (Layout.bank l P A E U W)
    (max (Fintype.card (M.layout.Result l J (g+l+J) c W)) (r * Fintype.card Y)))

def plain (X : Type) [Fintype X] (c : ℕ) :=
  Fintype.card ((X × (M.layout.groups l J (g+l+J)).Segment c × Ax l A) × High l P A)

theorem plain_short : Short (core M l J g pos u) (plain M l J g X c) :=
  shared_short _ u

theorem mainBase_gt (c : ℕ) (W Y : Type) [Fintype W] [Fintype Y] [AddCommGroup W] (r : ℕ) :
    1 < mainBase M l J g c W Y r := by unfold mainBase; omega

include v in
theorem main_table {r k : ℕ} (hk : 0 < k) (h : Exact (core M l J g pos u) k (r^k)) :
    let R := mainBase M l J g c W Y r ^ k
    1 < R ∧ Layout.bank l P A E U W ^ k ≤ R ∧
      ∃ Q : M.layout.Bundled l J g c k W R, M.layout.Valid g pos Q := by
  obtain ⟨D,rep⟩ := h
  let z := mainBase M l J g c W Y r
  have bank : Layout.bank l P A E U W ≤ z := by unfold z mainBase; omega
  refine ⟨gt (mainBase_gt M l J g c W Y r) hk,Nat.pow_le_pow_left bank k,?_⟩
  refine M.layout.short pos u v D rep ?_ ?_ ?_
  · rw [← mul_pow]
    exact Nat.pow_le_pow_left (show r * Fintype.card Y ≤ z from by unfold z mainBase; omega) _
  · rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left ((le_max_left _ _).trans bank) _
  · rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (show Fintype.card (M.layout.Result l J (g+l+J) c W) ≤ z from by
      unfold z mainBase; omega) _

end Close.Search
