import Submission.Close.Select.Program

/-! The two selected lists reside in disjoint live prefixes. The
continuation obtains only computed bank readers through embeddings
of the RAM context. There is no oracle for the chosen linear forms. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open Word3.Ram BOne.MenuCode BOne.Arrays
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
variable {D : Type} {F V : D → Type} {J l k R : ℕ}
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    [∀ i, Nonempty (F i)] [∀ i, Nonempty (V i)]
    (S : Sheet l J H E U D F V)
    {A : Type} {C : Context A} {n T q : A → ℕ}
    {L : (x : A) → Grid (n x*k) H E U W}
    {R₁ R₂ : ℕ}

theorem installed (front : Forms S B.frontRule k R₁) (back : Forms S B.tailRule k R₂)
    (w : Width C n) (r : Banks C (fun x => n x*k) L) (t : NatFast C T)
    {M Z Cost : A → ℕ} {f : (x : A) → Fin (M x) → ℤ}
    (z : NatFast C Z)
    (next : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → A⦄, Embeds D C π →
      Banks D (fun y => n (π y)*k) (fun y => B.selected (L (π y)) S (T (π y))) →
      Paid D (Z ∘ π) (Cost ∘ π) (M := M ∘ π) (fun y => f (π y))) :
    Paid C (fun x => Z x + backSpace R₂ (widthOf l J (Fin (b+1)) H E U W) k b n x +
         frontSpace R₁ (widthOf l J (Fin (a+1)) H E U (Blank p)) k a n x)
      (fun x => frontCost R₁ n x + (backCost R₂ n x + Cost x)) f := by
  let v := fun x => B.chooseFront (L x) S (T x)
  let cost := fun x => backCost R₂ n x + Cost x
  refine BOne.MenuCode.installed (d := length h (fun x => n x*k)) (r := v)
    (B.code_front S front w r t) (L := cost) (z.add (space_back w R₂ _ k b)) ?_
  intro Y E π e left
  have loaded : Loaded E (fun y => n (π y)*k) h a (fun y => v (π y)) := left
  let u := fun y => B.chooseBack (L (π y)) (v (π y)) S (T (π y))
  have job := B.code_back S back (w.pull e) (r.pull e) (e.nat t) loaded
  refine BOne.MenuCode.installed (d := length h (fun y => n (π y)*k)) (r := u)
    job (L := Cost ∘ π) (e.nat z) ?_
  intro Y' E' ρ e' right
  have i := e.chain e'
  have loaded' : Loaded E' (fun y => n (π (ρ y))*k) h b (fun y => u (ρ y)) := right
  exact next i (B.read_shifted ((w.pull i).right k) (r.pull i) (loaded.pull e') loaded')

end Coordinates
end Close.Choose
