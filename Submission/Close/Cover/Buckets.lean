import Submission.Close.Cover.Growth

/-! Read a representative vector through the average of packed
identifiers. It is exact whenever a retained position uses that
bucket. A bucket containing distinct keys contributes zero in all
three roles. Empty buckets use the RAM division-by-zero convention. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

namespace Bin

def loc (i : Fin n) := place x r b i

def store (w : Fin n → ℕ) := bins (addr ∘ loc x r) w

def size := store x r (fun _ => 1)
def ids := store x r (fun i => (addr (x i)).val)

def index (a : Dig p b) : Fin (p^s) :=
  ⟨(ids x r (addr a) / size x r (addr a)) % p^s,Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos _)⟩

def name (a : Dig p b) := (Numbering.labels p s).symm (index x r a)

theorem size_pos (i : Fin n) : 0 < size x r (addr (loc x r i)) := by
  let w := fun k => if addr (loc x r i) = addr (loc x r k) then (1:ℕ) else 0
  have h : 1 = w i := by simp [w]
  exact h.le.trans (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem total (i : Fin n) (h : clear x r i) :
    ids x r (addr (loc x r i)) = (addr (x i)).val * size x r (addr (loc x r i)) := by
  unfold ids size store bins
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Function.comp_apply,addr_eq]
  by_cases e : loc x r i = loc x r k
  · simp [e,same_key x r b h e]
  · simp [e]

theorem find (i : Fin n) (h : clear x r i) : name x r (loc x r i) = x i := by
  have h' : index x r (loc x r i) = addr (x i) := by
    apply Fin.ext
    simp only [index,total x r i h,Nat.mul_div_cancel _ (size_pos x r i),
      Nat.mod_eq_of_lt (addr (x i)).isLt]
  exact (congrArg (Numbering.labels p s).symm h').trans
    ((Numbering.labels p s).symm_apply_apply (x i))

def weight (e : ℕ) (i : Fin n) := if clear x r i then i.val^e else 0

def moment (e : ℕ) (a : Dig p b) : ℤ :=
  store x r (weight x r e) (addr a)

theorem expand (e : ℕ) (h : Dig p b → ℤ) :
    ∑ a, moment x r e a * h a = ∑ i, (weight x r e i:ℤ) * h (loc x r i) := by
  simp only [moment,store,bins,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [addr_eq,ite_mul]

end Bin
end Cover
end Close.Outer
