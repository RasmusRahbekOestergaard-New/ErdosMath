import Submission.Close.Flags.Limits

/-! Deduct the Markov and selector losses before taking products over
letters. Even the cross-position bound reserves positive slack after
both losses. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset

theorem front_power {p a x j : ℕ} [Fact p.Prime] (hp : Wide p)
    (h : x ≤ cost p a (110+1870360042009000000)) (hj : cost p a 185363886900000000 ≤ j) :
    x * (Fintype.card (low p a) * 6^(247186875806000000*a)) ≤
    unitLimit p a * p^(247186875806000000*a) * j := by
  rw [low_size]
  apply (Nat.mul_le_mul h (Nat.mul_le_mul_left _ (loss hp a).1)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hj)
  change _ ≤ cost p a 1814636113500000000 * cost p a 247186875806000000 * _
  simp only [product]
  exact raise a (by decide)

theorem back_power {p a x j : ℕ} [Fact p.Prime] (hp : Wide p)
    (h : x ≤ cost p a (110+2247186875946000000)) (hj : cost p a 185363886900000000 ≤ j) :
    x * (Fintype.card (low p a) * 6^(247186875806000000*a) * 2^(129639958131000000*a)) ≤
    unitLimit p a * ((p^2)^(247186875806000000*a) * p^(129639958131000000*a)) * j := by
  rw [low_size,← pow_mul p 2,← mul_assoc (2:ℕ) 247186875806000000 a]
  apply (Nat.mul_le_mul h (Nat.mul_le_mul (Nat.mul_le_mul_left _ (loss hp a).1)
    (loss hp a).2)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hj)
  change _ ≤ cost p a 1814636113500000000 *
    (cost p a (2*247186875806000000) * cost p a 129639958131000000) * _
  simp only [product]
  exact raise a (by decide)

namespace Design
variable {T V : Type} [AddCommGroup T] [Fintype T] [AddCommGroup V] [Fintype V]
    {p a l J g c : ℕ} [Fact p.Prime]
    (μ : Motion (Grid V J) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)
variable {gen : ℕ → AddSubgroup (Grid V J)}

theorem ledger (good : Good (d.plane μ) μ gen) (hp : Wide p) (ha : 0 < a) (hl : Layers p a J)
    (h : d.Counts μ g) : d.Fees μ gen J g (Fintype.card V) := by
  constructor
  · exact h.names
  · rw [sites_dim]
    apply (Nat.mul_le_mul_right (radix p a) (d.bill μ good ha hl Kind.holes h.holes)).trans
    apply le_trans _ (Nat.mul_le_mul_left _ h.cutoff)
    change _ * cost p a 1000000000000000000 ≤ cost p a 1814636113500000000 * _
    rw [product,product]
    exact raise a (by decide)
  · apply (d.bill μ good ha hl Kind.views h.views).trans
    apply le_trans _ (Nat.mul_le_mul_left _ h.cutoff)
    change _ ≤ cost p a 1814636113500000000 * _
    rw [product]
    exact raise a (by decide)
  · exact front_power hp (d.bill μ good ha hl qualified h.pass) h.cutoff
  · exact front_power hp (d.bill μ good ha hl coincident h.equal) h.cutoff
  · exact back_power hp (d.bill μ good ha hl joint h.full) h.cutoff

theorem flag (K : Type) [Field K] [Module K V]
    (hv : 3 ≤ Fintype.card V) (hj : 0 < J) (hp : Wide p) (ha : 0 < a) (hl : Layers p a J)
    (h : d.Counts μ g) :
    ∃ gen, Growth gen J (Fintype.card V) ∧ d.Fees μ gen J g (Fintype.card V) := by
  obtain ⟨gen,e⟩ := Flags.exists_good (d.plane μ) μ K hv hj
  exact ⟨gen,e.1,d.ledger μ e hp ha hl h⟩

end Design
end Close.Space
