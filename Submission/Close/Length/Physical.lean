import Submission.Close.Construction
import Submission.Close.Length.Embed
import Submission.Close.Length.Rates

/-! A finite stopping index always suffices to produce an embedded
engine. Whether its price attains the numerical target is a different
question, exposed here at the level of the five actual tensors. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length

variable {p q d τ k r : ℕ} [Fact p.Prime]

open Close.Construction Close.Space

variable {a l s : ℕ} (B : Block p a)

def actual (l s : ℕ) :=
  B.design.price B.move B.chain l height (l*boundary) (Fintype.card (Strip p a))
    (Design.span_pos p a l) s

theorem engine (hl : height ≤ l) (s : ℕ) :
    ∃ M : Engine p (a*l) (Upper p a l) (Lower p a l),
      M.price = max (base p (a*l)) (actual B l s) := by
  have u := height_pos.trans_le hl
  exact compile B.move B.design B.chain B.positive u Fintype.card_pos B.field.wide.space
    B.layers (alphabet p a l B.positive u) height_pos (Design.span_pos p a l)
    (Nat.mul_pos u boundary_pos) s

theorem ceiling_price (hl : height ≤ l)
    (h : B.design.Verified B.move B.chain l s) :
    actual B l s ≤ base p (a*l) := by
  have u := height_pos.trans_le hl
  rw [base_rate]
  exact B.design.priced B.move B.chain B.field.wide (alphabet p a l B.positive u) B.layers
    B.flag.1 Fintype.card_pos (Design.span_pos p a l) B.flag.2
    (B.design.letter_bound B.move B.positive height_pos hl B.layers B.counts
      (chosen_sizes B.field.wide B.positive)) h.1 h.2.1 h.2.2

theorem engine_of_powers (hl : height ≤ l)
    (h : B.design.SmallPowers B.move B.chain l) :
    ∃ M : Engine p (a*l) (Upper p a l) (Lower p a l), M.price = base p (a*l) := by
  obtain ⟨s,t⟩ := B.design.reaches B.move B.chain h
  obtain ⟨M,hM⟩ := engine B hl s
  exact ⟨M,hM.trans (max_eq_left (ceiling_price B hl (t _ le_rfl)))⟩

theorem field (hτ : 1 ≤ τ) (P A : ℕ) :
    ∃ p, P ≤ p ∧ Wide p τ ∧ ∃ hp : Fact p.Prime,
      ∃ a, A ≤ a ∧ Nonempty (@Block p a hp) := by
  obtain ⟨p,large,h,u⟩ := Orbit.log_prime P (10000000000000000*τ)
  letI : Fact p.Prime := ⟨h⟩
  have w : Wide p τ := ⟨hτ,u⟩
  exact ⟨p,large,w,inferInstance,exists_block (posWide w) A⟩

end Length
end Close.Outer
