import Submission.Close.Cover.Ready

/-! A contraction is followed by a linear scan. The three moment
columns are generated from the original indices and remain accessible
throughout this one call. -/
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

variable {z : (x : X) → Fin (N x) → Dig p (S x)} {r : (x : X) → Plan p (S x) (M x)}
    {w : (x : X) → Fin (N x) → ℕ}

variable {H A : Type} [AddCommGroup H] [AddCommGroup A] [Fintype H] [Fintype A]
    {t : (x : X) → Dig p (S x)} {h e f g : ℕ}

variable (wiring : H × A ≃+ Dig p h)
    {v : (x : X) → Plan p (S x) (L x*h)}

include wiring in
theorem Bank.execute (u : Bank C D N S (fun x => L x*h) z v)
    (a : Series C t) (machine : Service C D K p H A L S)
    (i : Column C N S (fun x => L x*h) z v e)
    (j : Column C N S (fun x => L x*h) z v f)
    (k : Column C N S (fun x => L x*h) z v g) :
    Pay C D (K+1) (M := fun _ => 1)
      (single (fun x => Bin.value (z x) (v x) (t x) e f g)) := by
  let L' := fun x => Choose.flatten wiring (L x)
  let row := fun x (o : Fin (Tables.count H A (L x))) =>
    Bin.weigh (z x) (v x) (t x) (L' x) g (dest (key o)) *
      (Bin.input (z x) (v x) (t x) (L' x) e f).output o
  have answer := machine.start (u.access wiring a i j)
  refine (answer.collect (u := row) machine.live machine.read machine.fits ?_).replace ?_
  · intro Y B π r x Z Q ρ l m hm
    have rl := r.chain l
    exact ((u.pull rl).readout wiring (a.pull rl) (k.pull rl) (machine.depth.pull rl) m hm).mul
      (x l m hm)
  · intro x _
    exact Bin.render (z x) (v x) (t x) (L' x) e f g

def piece (K : ℕ) := 1+(1+(1+(K+1)))

include wiring in
theorem Bank.triple (u : Bank C D N S (fun x => L x*h) z v)
    (a : Series C t) (machine : Service C D K p H A L S) (e f g : ℕ) :
    Pay C D (piece K) (M := fun _ => 1)
      (single (fun x => Bin.value (z x) (v x) (t x) e f g)) := by
  refine (u.toGrid.moment e).use (b := 1+(1+(K+1))) machine.live ?_
  intro Y B π r i
  refine ((u.toGrid.moment f).pull r).use (b := 1+(K+1)) (machine.live.pull r) ?_
  intro Z Q ρ l j
  have rl := r.chain l
  refine ((u.toGrid.moment g).pull rl).use (b := K+1) (machine.live.pull rl) ?_
  intro U R σ y k
  have q := rl.chain y
  have i' : Column B (N ∘ π) (S ∘ π) (fun b => L (π b)*h) (fun b => z (π b)) (fun b => v (π b)) e := i
  have j' : Column Q (N ∘ (π ∘ ρ)) (S ∘ (π ∘ ρ)) (fun b => L (π (ρ b))*h)
      (fun b => z (π (ρ b))) (fun b => v (π (ρ b))) f := j
  exact (u.pull q).execute wiring (a.pull q) (machine.pull q) (i'.pull (l.chain y)) (j'.pull y) k

def signed (k : ℕ) := Fintype.card Distinct.Product * (piece k+1+1)+1

include wiring in
theorem Bank.score (u : Bank C D N S (fun x => L x*h) z v)
    (a : Series C t) (machine : Service C D K p H A L S) :
    Pay C D (signed K) (M := fun _ => 1)
      (single (fun x => Bin.score (z x) (v x) (t x))) := by
  let y := fun x => Bin.scoreAt (z x) (v x) (t x)
  have c (i) : Pay C D (piece K+1) (M := fun _ => 1) (single (fun x => y x i)) :=
    (u.triple wiring a machine (Distinct.a i) (Distinct.b i) (Distinct.c i)).multiply
      machine.live (Distinct.coeff i)
  simpa only [card_univ,signed,Bin.score,y] using Pay.fixed (s := y) machine.live c univ

end Cover
end Close.Outer
