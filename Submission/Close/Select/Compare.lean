import Submission.Close.Select.Read

/-! The selector materializes each score in a real word. A binary
combination keeps the first scalar live, evaluates the second, then
writes the result. Every comparison is over signed integers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Word3 Word3.Ram BOne.Arrays

def span {X : Type} (a : ℕ) (M : X → ℕ) (x : X) := a*M x

structure Pool (X : Type) where
  space : X → ℕ
  time : X → ℕ

def Cell {X : Type} (C : Context X) (M : Pool X) (a : ℕ) (f : X → ℤ) :=
  Scalar C (span a M.space) (span a M.time) f

structure Scale {X : Type} (C : Context X) (M : Pool X) : Prop where
  read : NatFast C M.space
  s : ∀ x, 0 < M.space x
  t : ∀ x, 0 < M.time x

namespace Cell

variable {X : Type} {C : Context X} {M : Pool X} {a b : ℕ} {f g k : X → ℤ}

theorem replace (h : Cell C M a f) (e : ∀ x, f x = g x) : Cell C M a g := (funext e) ▸ h

theorem widen (h : Cell C M a f) (e : a ≤ b) : Cell C M b f :=
  Paid.enlarge h (fun _ => Nat.mul_le_mul_right _ e) (fun _ => Nat.mul_le_mul_right _ e)

theorem binary (u : Scale C M) (p : Cell C M a f) (q : Cell C M b g)
    (r : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
      Fast D (f ∘ π) → Fast D (g ∘ π) → Fast D (k ∘ π)) :
    Cell C M (a+b+1) k := by
  have room : NatFast C (fun x => 1+span b M.space x) :=
    (NatFast.const C 1).add ((NatFast.const _ b).mul u.read)
  have program : Scalar C (fun x => (1+span b M.space x)+span a M.space x)
      (fun x => span a M.time x+(span b M.time x+1)) k := by
    refine Scalar.bind p (L := fun x => span b M.time x+1) room ?_
    intro Y D π e left
    have next : Scalar D (span b M.space ∘ π) (span b M.time ∘ π) (g ∘ π) := Paid.pull q e
    refine Scalar.bind next (W := fun _ => 1) (L := fun _ => 1) (NatFast.const D 1) ?_
    intro Z E ρ h right
    have last := r (e.chain h) (h.value left) right
    exact paid (NatFast.const E 1) (fun v _ _ => v.value last)
  refine program.enlarge ?_ ?_
  all_goals
    intro x
    have e := u.s x
    have t := u.t x
    simp only [span,Nat.add_mul,one_mul]
    omega

theorem minus (u : Scale C M) (p : Cell C M a f) (q : Cell C M b g) :
    Cell C M (a+b+1) (fun x => f x - g x) :=
  binary u p q (by intro Y D π e left right; exact left.sub right)

variable {r s : X → ℕ} {P Q : X → Prop}

def truth (P : Prop) : ℤ := Score.flag P

theorem compare (u : Scale C M)
    (h : Cell C M a (fun x => (r x : ℤ))) (j : Cell C M b (fun x => (s x : ℤ)))
    (c d : ℕ) :
    Cell C M (a+b+1) (fun x => truth (r x*c ≤ d*s x)) := by
  refine binary u h j ?_
  intro Y D π e left right
  have l := left.mul (Fast.const D (c : ℤ))
  have w := (Fast.const D (d : ℤ)).mul right
  have z : Tests D (fun y => (d:ℤ)*(s (π y):ℤ) < (r (π y):ℤ)*(c:ℤ)) := w.lt l
  apply Score.read_bit
  exact Tests.change z.not fun _ => by rw [not_lt]; norm_cast

theorem conj (u : Scale C M)
    (h : Cell C M a (fun x => truth (P x))) (j : Cell C M b (fun x => truth (Q x))) :
    Cell C M (a+b+1) (fun x => truth (P x ∧ Q x)) := by
  refine binary u h j ?_
  intro Y D π e left right
  apply (left.mul right).change
  intro y
  simp only [Function.comp_apply,truth,Score.flag]
  by_cases hp : P (π y) <;> by_cases hq : Q (π y) <;> simp [hp,hq]

theorem toFlag (h : Cell C M a (fun x => truth (P x))) {v : X → Bool}
    (ok : ∀ x, v x = true ↔ P x) :
    Scalar C (span a M.space) (span a M.time) (fun x => BOne.MenuCode.flag (v x)) := by
  refine Cell.replace h ?_
  intro x
  by_cases e : P x
  · simp [truth,Score.flag,BOne.MenuCode.flag,e,(ok x).mpr e]
  · simp [truth,Score.flag,BOne.MenuCode.flag,e,mt (ok x).mp e]

end Cell
end Close.Choose
