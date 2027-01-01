import Submission.Close.Outer.Hamming

/-! Obtain the weight of the nonzero residues on one coordinate
by subtracting two unit-weight answers. No table of exceptional
pairs is inspected or stored. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Word3.Rank Finset
namespace Tables
open FilterRows

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

namespace Ink
variable {s : ℕ} (u : Ink p d n H E) (r : Plan p n s) (j : ℕ)

def probe (i : Fin n) (test : Bool) (z : Dig p n) : Dig p (s+1) :=
  Fin.append (project r j z) (fun _ : Fin 1 => if test then z i else 0)

theorem pass (i : Fin n) (test : Bool) (x y z : Dig p n) :
    probe r j i test x + probe r j i test y - probe r j i test z = 0 ↔
      project r j (x+y-z) = 0 ∧ (test = true → (x+y-z) i = 0) := by
  have a (v : Dig p n) : headPart 1 (probe r j i test v) = project r j v :=
    funext fun t => by simp only [headPart,tailPart,probe,Fin.append_left]
  have b (v : Dig p n) : tailPart s (probe r j i test v) =
      fun _ : Fin 1 => if test then v i else 0 := funext fun t => by simp only [headPart,tailPart,probe,Fin.append_right]
  rw [← parts (b := s) (c := 1),a,a,a,b,b,b,map_sub,map_add]
  apply and_congr_right
  intro _
  cases test <;> simp [funext_iff,sub_eq_zero]

def tally (i : Fin n) (test : Bool) : Ink p d (s+1) H E where
  left z := probe r j i test (u.left z)
  right z := probe r j i test (u.right z)
  target z := probe r j i test (u.target z)
  f _ := 1
  g _ := 1

def diff (i : Fin n) (o : Fin (count H E d)) : ℤ :=
  (u.tally r j i false).output o - (u.tally r j i true).output o

theorem bit_entry (i : Fin n) (q : Query d H E) (k : Ax d E) :
    (u.tally r j i false).term q k - (u.tally r j i true).term q k =
      (atom r j (u.residual q k) (if u.residual q k i = 0 then 0 else 1) : ℤ) := by
  let z := u.residual q k
  have e (t : Bool) : (u.tally r j i t).residual q k = 0 ↔
      project r j z = 0 ∧ (t = true → z i = 0) :=
    pass r j i t (u.left (fst q k)) (u.right (snd q k)) (u.target (dest q))
  unfold term
  rw [if_congr (e false) rfl rfl,if_congr (e true) rfl rfl]
  change (if project r j z = 0 ∧ _ then (1:ℤ)*1 else 0) -
    (if project r j z = 0 ∧ _ then (1:ℤ)*1 else 0) =
    (atom r j z (if z i = 0 then 0 else 1) : ℤ)
  by_cases v : project r j z = 0 <;> by_cases l : z i = 0 <;> simp [v,l,atom]

theorem difference_sum (o : Fin (count H E d)) :
    ∑ i, u.diff r j i o = (u.error r j (key o) : ℤ) := by
  simp only [diff,output,query,← sum_sub_distrib,bit_entry]
  rw [sum_comm,error,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases w : project r j (u.residual (key o) k) = 0 <;> simp [atom,w,distance]

end Ink
end Tables
end Close.Outer
