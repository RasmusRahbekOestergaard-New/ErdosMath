import Submission.Close.Orbit.Exponent

/-! Fixed-histogram sampling, adapted from BOne.SevenAverage.
Both estimates are for the same family of legal nine-point layouts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape
open Word3.Orbit
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev Layout (I : Type) [Fintype I] (k : ℕ) := Assignments I (counts k)

def crossings (x y : Layout I k) (r : I → Plane) :=
  ∑ i, cross (x.val i) (y.val i) (r i)

theorem same_bound (x : Layout I k) (p : Bool) :
    (𝔼 r : I → Plane, base p ^ crossings x x r) = budget true p k := by
  have he := avg_prod (fun (i : I) (t : Plane) => base p ^ cross (x.val i) (x.val i) t)
  simp only [prod_pow_eq_pow_sum,same_avg] at he
  unfold crossings
  rw [he,hist_prod x.val (fun a => rate true p (kind a.1)),x.property] <;> rfl

theorem different [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = units*k)
    (x : Layout I k) (r : I → Plane)
    (a : ℝ) (ha : 0 ≤ a) (u : Pattern → ℕ) (hu : ∀ i, 0 < u i)
    (b : Pattern → ℝ) (hb : ∀ i v,
      (∑ j : Pattern, (per j.1 : ℝ) * a^cross i j v * u j) ≤ units * b i * (u i:ℝ)) :
    (𝔼 t : Layout I k, a ^ crossings x t r) ≤
      ((Fintype.card I:ℝ)+1)^207 * ∏ i, b i ^ counts k i := by
  classical
  let L (g : I) (j : Pattern) := a ^ cross (x.val g) j (r g) * (u j : ℝ)
  let U (g : I) := b (x.val g) * (u (x.val g):ℝ)
  have hL (g : I) (j : Pattern) : 0 ≤ L g j := by unfold L; positivity
  have hU (g : I) : ∑ j, (counts k j : ℝ) * L g j ≤ (Fintype.card I:ℝ) * U g := by
    rw [hN]
    have h := mul_le_mul_of_nonneg_left (hb (x.val g) (r g)) (Nat.cast_nonneg k)
    rw [mul_sum] at h
    apply le_trans _ (h.trans_eq ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro i _
      unfold counts L
      push_cast
      ring
    · unfold U
      push_cast
      ring
  let W := ∏ i, (u i : ℝ) ^ counts k i
  have hw : 0 < W := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hu i)) _
  have hh := histogram_expect (counts k) ((total k).trans hN.symm)
    (count_pos hk) L hL U hU
  have h1 (t : Layout I k) : (∏ g, L g (t.val g)) = a ^ crossings x t r * W := by
    unfold L
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,hist_prod t.val (fun i => (u i:ℝ)),t.property]
    rfl
  have h2 : (∏ g, U g) = (∏ i, b i ^ counts k i) * W := by
    unfold U
    rw [prod_mul_distrib,hist_prod x.val b,hist_prod x.val (fun i => (u i:ℝ)),x.property]
  rw [avg_congr h1,←expect_mul,h2,patterns,←mul_assoc] at hh
  exact (mul_le_mul_iff_left₀ hw).mp hh

theorem changed_bound [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = units*k)
    (x : Layout I k) (r : I → Plane) (p : Bool) :
    (𝔼 t : Layout I k, base p ^ crossings x t r) ≤
      ((Fintype.card I:ℝ)+1)^207 * budget false p k :=
  different hk hN x r _ (base_pos p).le (fun i => tilt p (kind i.1)) (fun _ => tilt_pos ..)
    (fun i => rate false p (kind i.1)) (fun i v => (changed_avg p i v).le)

end Close.Orbit
