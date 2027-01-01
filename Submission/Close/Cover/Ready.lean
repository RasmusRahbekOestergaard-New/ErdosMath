import Submission.Close.Cover.Stores

/-! Load any moment as a real array and pass its reader to the next
program. Both input vectors and the affine target are addressed
through the same projection. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p : ℕ} [Fact p.Prime] {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {N M S L : X → ℕ} {K : ℕ}

variable {z : (x : X) → Fin (N x) → Dig p (S x)} {r : (x : X) → Plan p (S x) (M x)}
    {w : (x : X) → Fin (N x) → ℕ}

variable {H A : Type} [AddCommGroup H] [AddCommGroup A] [Fintype H] [Fintype A]
    {t : (x : X) → Dig p (S x)} {h e f g : ℕ}

def Column (C : Context X) (N S M : X → ℕ) (z : (x : X) → Fin (N x) → Dig p (S x))
    (r : (x : X) → Plan p (S x) (M x)) (e : ℕ) :=
  Fill.Local C (fun x => p^M x) (fun x i =>
    (Bin.store (z x) (r x) (Bin.weight (z x) (r x) e) i : ℤ))

theorem Column.pull (u : Column C N S M z r e) (i : Embeds E C π) :
    Column E (N ∘ π) (S ∘ π) (M ∘ π) (fun y => z (π y)) (fun y => r (π y)) e :=
  by intro Z B ρ v j hj; exact u (i.chain v) j hj

theorem Column.get (u : Column C N S M z r e) (m : Width C M)
    {v : (x : X) → Dig p (M x)} (q : Series C v) :
    Fast C (fun x => Bin.moment (z x) (r x) e (v x)) :=
  u C.self (fun x => addr (v x)) (read_addr m q)

theorem Bank.third (u : Bank C D N S M z r) (a : Series C t)
    {v : (x : X) → Dig p (M x)} (b : Series C v) :
    Series C (N := M) (fun x => Bin.third (r x) (t x) (v x)) :=
  (FilterRows.image u.room.s u.rows u.room.m.read a).zip b (· - ·)

theorem flat (w : H × A ≃+ Dig p h)
    {v : (x : X) → Loc (L x) H A} (q : Series C v) :
    Series C (N := fun x => L x*h) (fun x => Choose.flatten w (L x) (v x)) :=
  Series.flatten (m := L) (d := h) (q.map w)

variable (wiring : H × A ≃+ Dig p h)
    {v : (x : X) → Plan p (S x) (L x*h)}

theorem Bank.access (u : Bank C D N S (fun x => L x*h) z v)
    (a : Series C t) (j : Column C N S (fun x => L x*h) z v e)
    (k : Column C N S (fun x => L x*h) z v f) :
    Tables.Access C L S (fun x =>
      Bin.input (z x) (v x) (t x) (Choose.flatten wiring (L x)) e f) := by
  intro Y E π i q hq
  have b := u.pull i
  have y := flat wiring hq
  have name := b.name y
  have last := b.name (b.third (a.pull i) y)
  constructor <;> dsimp only [Bin.input]
  · exact name
  · exact name
  · exact (a.pull i).zip last (· - ·)
  · exact j i (fun x => addr (Choose.flatten wiring (L (π x)) (q x))) (read_addr b.room.m y)
  · exact k i (fun x => addr (Choose.flatten wiring (L (π x)) (q x))) (read_addr b.room.m y)

theorem Bank.readout (u : Bank C D N S (fun x => L x*h) z v)
    (a : Series C t) (j : Column C N S (fun x => L x*h) z v g)
    (w : Width C L) (i : (x : X) → Fin (Tables.count H A (L x)))
    (hi : NatFast C (fun x => (i x).val)) :
    Fast C (fun x => Bin.weigh (z x) (v x) (t x) (Choose.flatten wiring (L x)) g
      (dest (key (i x)))) :=
  j.get u.room.m (u.third a (flat wiring (read_dest w i hi)))

end Cover
end Close.Outer
