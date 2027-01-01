import Submission.Close.Submission.Machine

/-! The price test below involves five finite rational tensors.
Once it holds for a single installation per κ, the very same machine
gives the original EndStatement bound, including the polylog overhead. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Race
open Close Close.Outer Close.Launch Close.Construction
open EndStatement

variable {κ : ℕ}

namespace Installation
variable (I : Installation κ)

def Checks (s : ℕ) : Prop :=
  letI : Fact I.p.Prime := I.prime
  I.block.design.Verified I.block.move I.block.chain I.l s

def Powers : Prop :=
  letI : Fact I.p.Prime := I.prime
  I.block.design.SmallPowers I.block.move I.block.chain I.l

theorem priced {s : ℕ} (v : I.Checks s) :
    I.price s = Length.base I.p (I.a*I.l) := by
  letI : Fact I.p.Prime := I.prime
  exact max_eq_left (Length.ceiling_price I.block I.large v)

theorem reaches (v : I.Powers) : ∃ r, ∀ s ≥ r, I.Checks s := by
  letI : Fact I.p.Prime := I.prime
  exact I.block.design.reaches I.block.move I.block.chain v

theorem estimate {s k : ℕ} (hk : 0 < k)
    (v : I.price s = Length.base I.p (I.a*I.l)) (n : ℕ) :
    (I.clock s k n : ℝ) ≤ (↑(I.p^(k*Length.gross (I.a*I.l)) : ℕ) : ℝ) *
      ((n:ℝ)+2)^Length.elapsed := by
  letI : Fact I.p.Prime := I.prime
  have hq := Nat.mul_pos I.block.positive (Space.height_pos.trans_le I.large)
  unfold clock
  rw [v]
  exact Length.cost hq hk I.wide n

theorem timed {s : ℕ} (v : I.price s = Length.base I.p (I.a*I.l)) :
    ∃ (P : List Instr) (b : ℕ) (T : ℕ → ℕ), BigO T Space.race ∧
      ∀ n (x : ThreeSum.Instance n), (∀ a ∈ ThreeSum.input x, a.natAbs ≤ n^κ) →
        ∀ W ≥ b * (n.log2+1), ThreeSum.SolvedBy x P W (T n) := by
  obtain ⟨k,c,hk,bin,machine⟩ := I.official s
  obtain ⟨T,bigo,le⟩ := time_bound (r := Space.race) (by norm_num [Space.race])
    Length.time_margin.1 Length.time_margin.2 bin.factor bin.power
    (I.p^(k*Length.gross (I.a*I.l)))
  exact ⟨bin.code,bin.word,T,bigo,fun n x h W hw =>
    (machine n x h W hw _ (le _ _ (I.estimate hk v n))).2⟩

end Installation

theorem bound_of_price
    (h : ∀ κ, ∃ (I : Installation κ) (s : ℕ),
      I.price s = Length.base I.p (I.a*I.l)) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  intro κ
  obtain ⟨I,s,test⟩ := h κ
  exact I.timed test

theorem bound_of_checks (h : ∀ κ, ∃ (I : Installation κ) (s : ℕ), I.Checks s) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  apply bound_of_price
  intro κ
  obtain ⟨I,s,test⟩ := h κ
  exact ⟨I,s,I.priced test⟩

theorem bound_of_powers (h : ∀ κ, ∃ I : Installation κ, I.Powers) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  apply bound_of_checks
  intro κ
  obtain ⟨I,pow⟩ := h κ
  obtain ⟨s,u⟩ := I.reaches pow
  exact ⟨I,s,u s le_rfl⟩

end Race
