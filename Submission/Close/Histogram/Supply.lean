import Submission.Close.Histogram.Rates

/-! At a single fixed prime, all sufficiently large multiples of
the replication period supply both sides of every tag. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
open Close.Output Filter
namespace Rates
variable {p a : ℕ} [Fact p.Prime]

theorem head (hp : Wide p) (e : Part) :
    ∀ᶠ a : ℕ in atTop, bits ((budget p a : ℝ)*Fintype.card (anchor p a)) ≤
      (span p a : ℝ)*e.entropy := by
  have h := general (z := 362954062000000000) hp (by decide)
    (r := e.entropy) ((by norm_num [Face.Final.header] :
      ((362954062000000000:ℕ):ℝ)/10^18 = Face.Final.header).le.trans e.room.le)
  have eq (a : ℕ) : Fintype.card (anchor p a) = cost p a 362954062000000000 := by
    simp only [anchor,Close.Tensor.Transform.Digits,Fintype.card_fun,Fintype.card_fin,
      ZMod.card,cost]
  simpa only [eq,one_mul] using! pay (B := 1) zero_lt_one h

theorem words (hp : Wide p) (e : Part) :
    ∀ᶠ a : ℕ in atTop, bits ((budget p a : ℝ)*(required p a e : ℝ)) ≤
      (span p a : ℝ)*(physical e - e.loss) := by
  cases e with
  | col =>
    have h : ((623173166063000000:ℕ):ℝ)/10^18 ≤ physical .col - Part.col.loss := by
      rw [physical,Part.col_loss]
      have b := Face.Final.physical_valid
      norm_num [Face.Final.high] at b ⊢
      linarith only [b]
    simpa only [required,one_mul] using! pay (B := 1) zero_lt_one (general hp (by decide) h)
  | row =>
    have h : ((1204578648206000000:ℕ):ℝ)/10^18 ≤ physical .row - Part.row.loss := by
      rw [Part.row_loss]
      norm_num [physical]
    simpa only [required,Nat.cast_mul] using
      pay (Nat.cast_pos.mpr (pow_pos (by decide) _) : 0 < ((3^tags:ℕ):ℝ)) (general hp (by decide) h)

structure Enough (p a : ℕ) [Fact p.Prime] : Prop where
  integral : 10^10 ∣ Space.multiplicity p a
  size : ∀ e, bits ((budget p a : ℝ)*(required p a e : ℝ)) ≤
    (span p a : ℝ)*(physical e - e.loss)
  profile : ∀ e : Part, bits ((budget p a : ℝ)*Fintype.card (anchor p a)) ≤
    (span p a : ℝ)*e.entropy

theorem enough (hp : Wide p) :
    ∀ᶠ a : ℕ in atTop, 10^10 ∣ a → Enough p a := by
  filter_upwards [head hp .col,head hp .row,words hp .col,words hp .row] with a u v w z
  intro h
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _,
    fun e => by cases e; exact w; exact z,fun e => by cases e; exact u; exact v⟩

variable {T : Type} (B : Order T (Space.multiplicity p a)) (t : T) (h : Enough p a)
include h

theorem supply (e : Part) : required p a e ≤ (e.pool B.plan t).card := by
  refine e.pool_size B.plan t B.frequency (e.integral_boxes t B h.integral)
    (required_pos p a e) ?_
  rw [slots]; simpa only [mul_sub] using! h.size e

theorem spread (e : Part) {x : Bits (Sites p a) Plane} (hx : x ∈ e.pool B.plan t) :
    ((e.pool B.plan t).filter (fun u => Part.profile u = Part.profile x)).card *
      Fintype.card (anchor p a) ≤ (e.pool B.plan t).card :=
  e.thin B.plan t B.frequency (e.integral_boxes t B h.integral)
    Fintype.card_pos (h.profile e) hx

end Rates
end Close.Histogram
