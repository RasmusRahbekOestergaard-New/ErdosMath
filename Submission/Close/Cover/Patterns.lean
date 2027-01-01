import Submission.Close.Cover.Walk

/-! Each iteration decodes one carry pattern, evaluates the 36 signed
terms for that target, then discards the temporary arrays. The integer
accumulator stays live across iterations. -/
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

variable {p : ℕ} [Fact p.Prime] {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {N M S L : X → ℕ} {K : ℕ}

variable {H A : Type} [AddCommGroup H] [AddCommGroup A] [Fintype H] [Fintype A]
    {h : ℕ} {w : (x : X) → Fin (N x) → ℕ}
    {z : (x : X) → Fin (N x) → Dig p (S x + 1)}
    {v : (x : X) → Plan p (S x + 1) (L x * h)}

variable (wiring : H × A ≃+ Dig p h)

def copies (S : X → ℕ) (x : X) := 2^S x

theorem copies_pos (S : X → ℕ) (x : X) : 1 ≤ copies S x :=
  pow_pos (by decide : 0 < 2) _

def gridRoom (k : ℕ) := 1 + (1 + signed k) + 3

include wiring in
theorem Grid.patterns (u : Grid C D N (fun x => S x+1) (fun x => L x*h) z v)
    (len : Width C S) (machine : Service C D K p H A L (fun x => S x+1)) :
    Pay C (D.repeat (copies S)) (gridRoom K) (M := fun _ => 1)
      (single fun x => Walk.singleGrid (z x) (v x)) := by
  let vals := fun x (i : Fin (copies S x)) (_ : Fin 1) =>
    Bin.score (z x) (v x) (Digit.aim p ((Numbering.patterns (S x)).symm i))
  refine (Pay.sum (u := vals) (a := 1+(1+signed K)) machine.live
    (len.capacity 2) (.const _ 1) (copies_pos S) machine.live.pos ?_).replace ?_
  · intro Y E π e i hi
    have hq := Digit.read_pattern (len.pull e) i hi
    have target := Digit.aim_read p (len.pull e) hq
    refine (u.pull e).install (K := signed K) ?_
    intro Z R ρ g bank
    exact bank.score wiring (target.pull g) (machine.pull (e.chain g))
  · intro x _
    exact Equiv.sum_comp (Numbering.patterns (S x)).symm
      (fun q => Bin.score (z x) (v x) (Digit.aim p q))

theorem Grid.next {B : X → ℕ} (u : Grid C D N (fun x => S x+1) (fun x => L x*h) z v)
    (base : NatFast C B) (weights : ReadEach C N w) :
    ReadEach C N (fun x => scale (z x) (v x) (L x*h) (B x) (w x)) := by
  intro Y E π e i hi
  exact (weights e i hi).mul ((NatFast.const E 1).add (((e.nat base).pow 2).mul (u.bad e i hi)))

end Cover
end Close.Outer
