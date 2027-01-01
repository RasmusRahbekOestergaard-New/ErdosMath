import Submission.Close.Cover.Patterns

/-! Realize the multiplicative-weights cover. A step gets a fresh
array of row identifiers and a fresh array of per-position errors.
Both survive during the recursive continuation. -/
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

theorem amplify {a : ℕ} {f : (x : X) → Fin (M x) → ℤ} (r : Pay C D a f) (S : X → ℕ) :
    Pay C (D.repeat (copies S)) a f :=
  r.reprice (fun _ => le_rfl) (fun x => Nat.le_mul_of_pos_left _ (copies_pos S x))

theorem Room.grid {a : ℕ} {f : X → ℤ}
    (u : Room C D p N (fun x => S x+1) M)
    (keys : Digit.Available C (fun x => S x+1) N p z) (weights : ReadEach C N w)
    (body : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Grid E (D.on π) (N ∘ π) (fun y => S (π y)+1) (M ∘ π)
        (fun y => z (π y)) (fun y => pick (z (π y)) (M (π y)) (w (π y))) →
      Pay E ((D.repeat (copies S)).on π) a (M := fun _ => 1) (single (f ∘ π))) :
    Pay C (D.repeat (copies S)) (buffers 9 + (8+a)) (M := fun _ => 1) (single f) := by
  have live := u.live.repeat (copies_pos S)
  have codes := FilterRows.choose u.live u.s u.m u.rows (u.scorer keys weights)
  refine (amplify codes S).use (b := 8+a) live ?_
  intro Y E π e bits
  have rows : FilterRows.Read E (fun y => S (π y)+1) (M ∘ π)
      (fun y => pick (z (π y)) (M (π y)) (w (π y))) := ⟨bits⟩
  have err := (u.pull e).errors (keys.pull e) rows (e.nat u.m.read)
  refine (amplify err (S ∘ π)).use (b := a) (live.pull e) ?_
  intro Z F ρ l bad
  exact body (e.chain l) ⟨u.pull (e.chain l),keys.pull (e.chain l),
    BOne.MenuCode.Codes.pull rows l,fun t => bad t⟩

def visitRoom (k t : ℕ) := t * (buffers 9 + 8 + gridRoom k + 1) + 1

theorem stepRoom (k t : ℕ) : visitRoom k (t+1) =
    buffers 9 + (8 + (gridRoom k + (visitRoom k t + 1))) := by
  unfold visitRoom
  ring

include wiring in
theorem run (t : ℕ) :
    ∀ {X : Type} {C : Context X} {D : Charge X} {N S L B : X → ℕ}
      {z : (x : X) → Fin (N x) → Dig p (S x + 1)}
      {w : (x : X) → Fin (N x) → ℕ},
      Service C D K p H A L (fun x => S x+1) →
      Room C D p N (fun x => S x+1) (fun x => L x*h) →
      Digit.Available C (fun x => S x+1) N p z → Width C S →
      NatFast C B → ReadEach C N w →
      Pay C (D.repeat (copies S)) (visitRoom K t) (M := fun _ => 1)
        (single fun x => Walk.visit (z x) (L x*h) (B x) t (w x)) := by
  induction t with
  | zero =>
    intro X C D N S L B z w machine _ _ _ _ _
    rw [visitRoom,zero_mul,zero_add]
    exact (machine.live.repeat (copies_pos S)).one (Fast.const C 0)
  | succ t ih =>
    intro X C D N S L B z w machine room keys len base weights
    rw [stepRoom]
    refine room.grid (a := gridRoom K + (visitRoom K t + 1)) keys weights ?_
    intro Y E π e rows
    have check := rows.patterns wiring (len.pull e) (machine.pull e)
    refine check.add (rows.room.live.repeat (copies_pos (S ∘ π))) ?_
    refine ih (machine.pull e) (room.pull e) (keys.pull e) (len.pull e) (e.nat base) ?_
    refine rows.next (e.nat base) (w := fun y => w (π y)) ?_
    intro Z F ρ i j hj; exact weights (e.chain i) j hj

include wiring in
theorem answer (t : ℕ) {B : X → ℕ}
    (machine : Service C D K p H A L (fun x => S x+1))
    (room : Room C D p N (fun x => S x+1) (fun x => L x*h))
    (keys : Digit.Available C (fun x => S x+1) N p z) (len : Width C S)
    (base : NatFast C B) :
    Pay C (D.repeat (copies S)) (visitRoom K (t*3)) (M := fun _ => 1)
      (single fun x => Walk.answer (z x) (L x*h) (B x) t) :=
  run wiring (t*3) machine room keys len base (w := fun _ _ => 1) (fun _ _ _ => NatFast.const _ 1)

end Cover
end Close.Outer
