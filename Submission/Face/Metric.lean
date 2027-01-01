import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The only metric axiom used below is the squared-distance comparison on a
segment. The two endpoint equations fix the parameter convention. -/

noncomputable section
set_option autoImplicit false
namespace Face

/-- A geodesic segment with the CAT(0) convexity estimate for squared distance. -/
def HasChords (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ z : X,
    dist z x = t * dist x y ∧ dist z y = (1-t) * dist x y ∧
    ∀ p : X, dist z p ^ 2 ≤ (1-t) * dist x p ^ 2 + t * dist y p ^ 2 -
      t * (1-t) * dist x y ^ 2

structure Sites (X : Type*) where
  A : X
  B : X
  C : X

namespace Sites
variable {X : Type*} [MetricSpace X] (T : Sites X)

def cost (u v w : ℝ) (o : X) : ℝ :=
  u * dist o T.A + v * dist o T.B + w * dist o T.C

def best (u v w : ℝ) : ℝ :=
  sInf (Set.range (T.cost u v w))

def HasCenters : Prop :=
  ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → ∃ o : X, T.cost u v w o = T.best u v w

theorem cost_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (o : X) : 0 ≤ T.cost u v w o :=
  add_nonneg (add_nonneg (mul_nonneg hu dist_nonneg) (mul_nonneg hv dist_nonneg))
    (mul_nonneg hw dist_nonneg)

theorem best_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (o : X) : T.best u v w ≤ T.cost u v w o := by
  unfold best
  refine csInf_le ?_ (Set.mem_range_self o)
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact T.cost_nonneg hu hv hw y

theorem le_best {u v w a : ℝ} (h : ∀ o : X, a ≤ T.cost u v w o) :
    a ≤ T.best u v w := by
  unfold best
  refine le_csInf ⟨_, Set.mem_range_self T.A⟩ ?_
  rintro _ ⟨y, rfl⟩
  exact h y

theorem best_mono {u v w u' v' w' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : u ≤ u') (hv' : v ≤ v') (hw' : w ≤ w') :
    T.best u v w ≤ T.best u' v' w' := by
  refine T.le_best fun o => (T.best_le hu hv hw o).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hu' dist_nonneg)
    (mul_le_mul_of_nonneg_right hv' dist_nonneg))
    (mul_le_mul_of_nonneg_right hw' dist_nonneg)

theorem absorb {u v w b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hb : 0 ≤ b) :
    T.best u v w + b * dist T.A T.B ≤ T.best (u+b) (v+b) w := by
  apply T.le_best
  intro o
  have h := T.best_le hu hv hw o
  have htri := dist_triangle T.A o T.B
  rw [dist_comm T.A o] at htri
  unfold cost at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left htri hb]

end Sites

/-- Remove an arbitrarily small first-order error without a topological limit. -/
theorem drop_error {a b k : ℝ} (hk : 0 ≤ k)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ b + t*k) : a ≤ b := by
  by_contra hbad
  have hab : 0 < a-b := sub_pos.mpr (lt_of_not_ge hbad)
  have hp : 0 < 2*(k+1) := by linarith
  let t := min 1 ((a-b)/(2*(k+1)))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hab hp)
  have he : t * (2*(k+1)) ≤ a-b :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  linarith only [h t ht (min_le_left _ _), he, ht, hab]

/-- A uniform quadratic error disappears under subdivision. Only the displayed
increment bound on the closed interval is needed. -/
theorem subdivide (f : ℝ → ℝ) {s d K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (step : ∀ x h : ℝ, 0 ≤ x → 0 ≤ h → x+h ≤ s →
      f x ≤ f (x+h) + h*d + h^2*K) :
    f 0 ≤ f s + s*d := by
  have run (h : ℝ) (hh : 0 ≤ h) (n : ℕ) (hn : (n:ℝ)*h ≤ s) :
      f 0 ≤ f ((n:ℝ)*h) + ((n:ℝ)*h)*d + ((n:ℝ)*h)*h*K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
      have prev := ih (by linarith only [hh, hn])
      have sx := step ((n:ℝ)*h) h (by positivity) hh hn
      linarith only [prev, sx]
  by_contra hbad
  have hgap : 0 < f 0 - (f s+s*d) := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨n, hn⟩ := exists_nat_gt (s^2*K / (f 0 - (f s+s*d)))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hlen : (n:ℝ) * (s / (n:ℝ)) = s := by field_simp
  have hmain := run (s / (n:ℝ)) (by positivity) n hlen.le
  rw [hlen] at hmain
  have hm : f 0 - (f s+s*d) ≤ s^2*K / (n:ℝ) := by
    calc
      _ ≤ s * (s / (n:ℝ)) * K := by linarith only [hmain]
      _ = _ := by ring
  have h1 := (le_div_iff₀ hn').mp hm
  have h2 := (div_lt_iff₀ hgap).mp hn
  linarith only [h1,h2]

end Face
