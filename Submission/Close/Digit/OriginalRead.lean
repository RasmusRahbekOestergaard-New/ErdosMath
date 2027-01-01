import Submission.Close.Digit.Original

/-! Fetch original inputs at offset i+1 from the input port of the
compiled program. The computed shift and its powers are word-bounded. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Word3.Carry Finset
namespace Digit

variable {p τ b n d : ℕ} [Fact p.Prime]

variable {κ q k : ℕ}

variable {X Y : Type} {C : Context X} {B : Context Y} {π : Y → X}
    {m w a : X → ℕ}

def Available (C : Context X) (m n : X → ℕ) (p : ℕ)
    (z : (x : X) → Fin (n x) → Dig p (m x)) :=
  ∀ ⦃Y : Type⦄ ⦃B : Context Y⦄ ⦃π : Y → X⦄, Embeds B C π →
    ∀ i : (y : Y) → Fin (n (π y)), NatFast B (fun y => (i y).val) →
      Series B (N := m ∘ π) (fun y => z (π y) (i y))

theorem Available.pull {n : X → ℕ} {z : (x : X) → Fin (n x) → Dig p (m x)}
    (h : Available C m n p z) (e : Embeds B C π) :
    Available B (m ∘ π) (n ∘ π) p (fun y => z (π y)) :=
  fun ⦃_ _ _⦄ g => h (e.chain g)

theorem aim_read (p : ℕ) {v : (x : X) → Carry.Pattern (m x)} (w : Width C m)
    (h : Series C v) [Fact p.Prime] :
    Series C (N := fun x => m x+1) (fun x => aim p (v x)) :=
  (read_correction w h p).map (fun a => ((Length.radix p-1:ℕ):ZMod p) + a)

open Close.Launch

theorem read_signed (S : Instance κ → ℕ) :
    Fill.Local (context Instance.n Instance.words S) (Instance.n ∘ Prod.fst)
      (fun z => z.1.x) := by
  intro Y E π e i hi
  refine port e (hi.add (.const _ 1)) ?_ ?_ ?_
  · intro y
    have h := (i y).isLt
    simp only [Function.comp_apply,Instance.words,List.length_ofFn] at *
    omega
  · intro y
    simp only [Port.tape,Instance.words,List.getD_cons_succ,List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ,List.getElem?_ofFn,dif_pos (i y).isLt]
    split
    · rfl
    · rename_i hn; exact (hn (i y).isLt).elim
  · refine ⟨κ,fun y => (limit (π y).1 (i y)).trans ?_⟩
    exact Nat.pow_le_pow_left ((size_le e y).trans (Nat.le_add_right ..)) _

theorem read_length (p : ℕ) [Fact p.Prime] (hq : 0 < q) (hk : 0 < k)
    (κ : ℕ) (h : NatFast C m) :
    Width C (fun x => length p q k κ (m x)) :=
  (Length.read_depth hq hk h).right _

theorem available (S : Instance κ → ℕ) (hp : Length.Wide p (power κ))
    (hq : 0 < q) (hk : 0 < k) :
    Available (context Instance.n Instance.words S)
      (fun z => length p q k κ z.1.n+1) (Instance.n ∘ Prod.fst) p (fun z => code z.1 p q k) := by
  have w := read_length p hq hk κ (size_read Instance.n Instance.words S)
  have l := w.add (Width.const _ 1)
  have t := ((l.capacity (Length.radix p)).sub (.const _ 1)).div (.const _ 3)
  intro Y E π e i hi
  refine read_code hp (l.pull e) ?_
  exact ((read_signed S e i hi).add (e.nat t)).change fun y =>
    (raw_eq (π y).1 hp hq hk (i y)).symm

end Digit
end Close.Outer
