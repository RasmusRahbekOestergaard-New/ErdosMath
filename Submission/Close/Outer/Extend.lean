import Submission.Close.Outer.Adapter

/-! Extra field digits are handled by fixing the two source suffixes.
The third tailPart is screened on output. An ordered pair occurs in
exactly one job even if distinct suffixes have the same sum. -/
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

variable {p d n b c : ℕ} [Fact p.Prime] {H E : Type}
    [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

abbrev Shade (p : ℕ) := ZMod p × ZMod p
abbrev batches (p c : ℕ) [Fact p.Prime] := Fintype.card (Shade p) ^ c

theorem batches_pos (p c : ℕ) [Fact p.Prime] : 1 ≤ batches p c :=
  pow_pos Fintype.card_pos _

theorem batches_eq (p c : ℕ) [Fact p.Prime] : batches p c = p^(2*c) := by
  unfold batches Shade; rw [Fintype.card_prod,ZMod.card,pow_mul,pow_two]

def headPart (c : ℕ) (x : Dig p (b+c)) : Dig p b := fun i => x (i.castAdd c)
def tailPart (b : ℕ) (x : Dig p (b+c)) : Dig p c := fun i => x (Fin.natAdd b i)

theorem parts (x y z : Dig p (b+c)) :
    headPart c x + headPart c y - headPart c z = 0 ∧ tailPart b x + tailPart b y = tailPart b z ↔
      x+y-z = 0 := by
  rw [sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨h,k⟩
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := b) (n := c)).surjective i
    cases j with
    | inl v => exact congrFun h v
    | inr v => exact congrFun k v
  · intro h
    exact ⟨funext fun i => congrFun h (i.castAdd c),funext fun i => congrFun h (Fin.natAdd b i)⟩

def shadeA (a : Ax c (Shade p)) : Dig p c := fun i => (a i).1
def shadeB (a : Ax c (Shade p)) : Dig p c := fun i => (a i).2

namespace Ink
variable (u : Ink p d (b+c) H E)

def narrow (a : Ax c (Shade p)) : Ink p d b H E where
  left z := headPart c (u.left z)
  right z := headPart c (u.right z)
  target z := headPart c (u.target z)
  f z := if tailPart b (u.left z) = shadeA a then u.f z else 0
  g z := if tailPart b (u.right z) = shadeB a then u.g z else 0

def gate (a : Ax c (Shade p)) (q : Query d H E) :=
  shadeA a + shadeB a = tailPart b (u.target (dest q))

def address (q : Query d H E) (k : Ax d E) : Ax c (Shade p) :=
  fun i => (tailPart b (u.left (fst q k)) i,tailPart b (u.right (snd q k)) i)

theorem line (q : Query d H E) (k : Ax d E) :
    ∑ a, (if u.gate a q then (u.narrow a).term q k else 0) = u.term q k := by
  rw [sum_eq_single (u.address q k)]
  · have h := parts (b := b) (c := c) (u.left (fst q k)) (u.right (snd q k)) (u.target (dest q))
    have x : tailPart b (u.left (fst q k)) = shadeA (u.address q k) := rfl
    have y : tailPart b (u.right (snd q k)) = shadeB (u.address q k) := rfl
    simp only [gate,term,narrow,residual,← x,← y,ite_true,eq_self]
    simp only [← h]
    by_cases hx : tailPart b (u.left (fst q k)) + tailPart b (u.right (snd q k)) =
        tailPart b (u.target (dest q)) <;> simp [hx]
  · intro a _ ne
    by_cases h : tailPart b (u.left (fst q k)) = shadeA a
    · have h' : tailPart b (u.right (snd q k)) ≠ shadeB a := by
        intro e
        exact ne (funext fun i => Prod.ext (congrFun h.symm i) (congrFun e.symm i))
      simp [term,narrow,h']
    · simp [term,narrow,h]
  · simp

def chunk (i : Fin (batches p c)) (j : Fin (count H E d)) :=
  let a := (numbering (Shade p) c).symm i
  if u.gate a (key j) then (u.narrow a).output j else 0

theorem exact_chunks (j : Fin (count H E d)) :
    ∑ i, u.chunk i j = u.output j := by
  let f := fun a => if u.gate a (key j) then (u.narrow a).output j else 0
  rw [show (∑ i, u.chunk i j) = ∑ a, f a from Equiv.sum_comp (numbering (Shade p) c).symm f]
  have e (a) : f a = ∑ k, if u.gate a (key j) then (u.narrow a).term (key j) k else 0 := by
    by_cases h : u.gate a (key j) <;> simp [f,h,output,query]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => u.line (key j) k)

end Ink
end Tables
end Close.Outer
