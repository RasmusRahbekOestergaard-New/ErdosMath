import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import BrownOzawa41

/-!
# Brown–Ozawa Proposition 4.1.9 — faithful expectation on the reduced crossed product
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Main result: BrownOzawa41.Regular.proposition419.
For a discrete group acting by complex star automorphisms on a unital
C*-algebra A, fix a faithful unital star representation on a Hilbert space H.
The reduced algebra is the operator norm closure on ℓ²(G,H).
The first section isolates a criterion for faithfulness. Regular.concrete
constructs all its data, and Regular.separates proves the criterion.
MatrixTest derives complete positivity from the bimodule identity.
Run with lake env lean -DwarningAsError=true BrownOzawa419.lean.
The definitions and theorems of BrownOzawa41.lean, which the original file repeated
verbatim, are imported from it instead.
-/

noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

private lemma factor {x : A} (h : 0 ≤ x) : ∃ y, x = star y * y :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

private lemma diag {M : CStarMatrix n n A} (h : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  obtain ⟨Y, rfl⟩ := factor h
  simp only [mul_apply, star_apply]
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

private lemma vanish {M : CStarMatrix n n A} (h : 0 ≤ M) (hd : ∀ i, M i i ≤ 0) :
    M = 0 := by
  obtain ⟨Y, rfl⟩ := factor h
  have hy : Y = 0 := by
    ext j i
    have hz := le_antisymm (hd i) (diag h i)
    simp only [mul_apply, star_apply] at hz
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (Y k i))).mp
        hz j (Finset.mem_univ _))
  rw [hy, mul_zero]

private lemma test {X : A} (hx : IsSelfAdjoint X)
    (h : ∀ Y : A, 0 ≤ -(star Y * X * Y) → -(star Y * X * Y) = 0) : 0 ≤ X := by
  let N := X⁻
  have hn : 0 ≤ N := CFC.negPart_nonneg X
  have hs : star N = N := (IsSelfAdjoint.of_nonneg hn).star_eq
  have e : star N * X * N = -(star N * N * N) := by
    calc
      _ = star N * (X⁺ - N) * N := by rw [show X⁺ - N = X from CFC.posPart_sub_negPart X hx]
      _ = _ := by rw [hs, mul_sub, show N * X⁺ = 0 from CFC.negPart_mul_posPart X,
        zero_sub, neg_mul]
  have z : star N * N * N = 0 := by
    simpa only [e, neg_neg] using h N (by rw [e, neg_neg]; exact star_left_conjugate_nonneg hn N)
  have zz : N * N = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hs]
    simpa only [hs, mul_assoc, zero_mul] using congrArg (fun t => t * N) z
  exact (CFC.negPart_eq_zero_iff X hx).mp
    ((CStarRing.star_mul_self_eq_zero_iff N).mp (by rwa [hs]))

theorem amplify (E : B →L[ℂ] A) (ι : A → B) (hs : ∀ a, ι (star a) = star (ι a))
    (he : ∀ b, E (star b) = star (E b)) (hp : ∀ b, 0 ≤ b → 0 ≤ E b)
    (hb : ∀ b a c, E (ι a * b * ι c) = a * E b * c)
    (M : CStarMatrix n n B) (hm : 0 ≤ M) : 0 ≤ M.map E := by
  apply test
  · have eq := (IsSelfAdjoint.of_nonneg hm).star_eq
    change star (M.map E) = M.map E
    ext i j
    rw [star_apply, map_apply, ← he, ← star_apply, eq, map_apply]
  intro Y hy
  apply vanish hy
  intro i
  rw [CStarMatrix.neg_apply, neg_nonpos]
  have hd := hp _ (diag (star_left_conjugate_nonneg hm (Y.map ι)) i)
  simpa only [mul_apply, star_apply, map_apply, Finset.sum_mul, map_sum, ← hs, hb] using hd
end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compatibility of the given action with the involution. -/
class StarAction (G A : Type*) [Group G] [CStarAlgebra A] [MulSemiringAction G A] : Prop where
  compatible : ∀ (g : G) (a : A), star (g • a) = g • star a

variable [StarAction G A]
abbrev K (G H : Type*) [NormedAddCommGroup H] := ↥(lp (fun _ : G => H) 2)
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

def act (g : G) : A →⋆ₙₐ[ℂ] A where
  toFun a := g • a
  map_zero' := smul_zero g
  map_add' := smul_add g
  map_smul' c a := smul_comm g c a
  map_mul' := smul_mul' g
  map_star' := fun a => (StarAction.compatible g a).symm

def shift : G →* Op (K G H) where
  toFun g := LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => x (g⁻¹ * i), by
        have hp : 0 < (2 : ENNReal).toReal := by norm_num
        exact (memℓp_gen_iff hp).mpr ((Equiv.mulLeft g⁻¹).summable_iff.mpr
          ((memℓp_gen_iff hp).mp (lp.memℓp x)))⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun x => by
      have hp : 0 < (2 : ENNReal).toReal := by norm_num
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp x]
      exact le_of_eq (congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
        ((Equiv.mulLeft g⁻¹).tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal))))
  map_one' := by
    ext x i
    change x ((1 : G)⁻¹ * i) = x i
    simp
  map_mul' := by
    intro g h
    ext x i
    change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i))
    rw [mul_inv_rev, mul_assoc]

variable (ρ : A →⋆ₐ[ℂ] Op H)

def diagonal : A →ₐ[ℂ] Op (K G H) where
  toFun a := lp.mapCLM (E := fun _ : G => H) (F := fun _ => H) 2
    (fun i => ρ (i⁻¹ • a)) (norm_nonneg a)
    (fun i => (NonUnitalStarAlgHom.norm_apply_le ρ.toNonUnitalStarAlgHom (i⁻¹ • a)).trans
      (NonUnitalStarAlgHom.norm_apply_le (act i⁻¹) a))
  map_zero' := by
    ext x i
    change ρ (i⁻¹ • (0 : A)) (x i) = 0
    simp
  map_one' := by
    ext x i
    change ρ (i⁻¹ • (1 : A)) (x i) = x i
    simp
  map_add' := by
    intro a b
    ext x i
    change ρ (i⁻¹ • (a+b)) (x i) = ρ (i⁻¹ • a) (x i) + ρ (i⁻¹ • b) (x i)
    simp [smul_add]
  map_mul' := by
    intro a b
    ext x i
    change ρ (i⁻¹ • (a*b)) (x i) = ρ (i⁻¹ • a) (ρ (i⁻¹ • b) (x i))
    simp [smul_mul']
  commutes' := by
    intro c
    ext x i
    change ρ (i⁻¹ • algebraMap ℂ A c) (x i) = c • x i
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one, map_smul, map_one]
    rfl
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

def integrated : SkewMonoidAlgebra A G →ₐ[ℂ] Op (K G H) :=
  liftNCAlgHom (diagonal ρ) shift (by
    intro a g
    ext x i
    change ρ (i⁻¹ • (g • a)) (x (g⁻¹ * i)) = ρ ((g⁻¹ * i)⁻¹ • a) (x (g⁻¹ * i))
    rw [mul_inv_rev, inv_inv, mul_smul])

theorem monomial (g : G) (a : A) (x : K G H) (i : G) :
    integrated ρ (single g a) x i = ρ (i⁻¹ • a) (x (g⁻¹ * i)) := by
  change liftNC ((diagonal ρ : A →ₐ[ℂ] Op (K G H)) : A →+ Op (K G H))
    shift (single g a) x i = _
  rw [liftNC_single]
  rfl

theorem adjoint (z : SkewMonoidAlgebra A G) :
    integrated ρ (adj z) = star (integrated ρ z) := by
  induction z using SkewMonoidAlgebra.induction_on' with
  | add x y hx hy => rw [adj_add, map_add, hx, hy, map_add, star_add]
  | single g a =>
    rw [adj_single]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left, lp.inner_eq_tsum,
      lp.inner_eq_tsum, ← (Equiv.mulLeft g).tsum_eq (fun i => inner ℂ (x i)
        (integrated ρ (single g a) y i))]
    apply tsum_congr
    intro i
    rw [monomial, monomial, inv_inv, show Equiv.mulLeft g i = g * i from rfl, inv_mul_cancel_left,
      mul_inv_rev, mul_smul, ← StarAction.compatible, ← StarAction.compatible,
      map_star, ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]

def polynomials : StarSubalgebra ℂ (Op (K G H)) where
  __ := (integrated ρ).range
  star_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨adj x, adjoint ρ x⟩

/-- Norm closure of the integrated regular representation. -/
def reduced := (polynomials (G := G) ρ).topologicalClosure

instance closedReduced : IsClosed (reduced (G := G) ρ : Set (Op (K G H))) :=
  (polynomials ρ).isClosed_topologicalClosure

abbrev Cross (G : Type*) [Group G] [MulSemiringAction G A] [SMulCommClass G ℂ A]
    [StarAction G A] := ↥(reduced (G := G) ρ)

def embed : SkewMonoidAlgebra A G →ₐ[ℂ] Cross ρ G :=
  (integrated ρ).codRestrict (reduced ρ).toSubalgebra fun x =>
    subset_closure (Set.mem_range_self (f := integrated (G := G) ρ) x)

theorem dense : DenseRange (embed (G := G) ρ) := by
  let s := Set.range (integrated (G := G) ρ)
  exact ((denseRange_inclusion_iff (subset_closure (s := s))).2 Set.Subset.rfl).comp
    (Set.rangeFactorization_surjective (f := integrated (G := G) ρ)).denseRange
    (continuous_inclusion subset_closure)

def block (i k : G) (T : Cross ρ G) : Op H :=
  (lp.evalCLM ℂ (fun _ : G => H) 2 i).comp
    (T.val.comp (lp.singleContinuousLinearMap ℂ (fun _ : G => H) 2 k))

theorem continuous_block (i k : G) : Continuous (block ρ i k) :=
  continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)

theorem block_embed (i k : G) (x : SkewMonoidAlgebra A G) :
    block ρ i k (embed ρ x) = ρ (i⁻¹ • x.coeff (i * k⁻¹)) := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | add x y hx hy =>
    rw [map_add, coeff_add, Finsupp.add_apply, smul_add, map_add, ← hx, ← hy]
    rfl
  | single g a =>
    apply ContinuousLinearMap.ext
    intro v
    change integrated ρ (single g a) (lp.single (E := fun _ : G => H) 2 k v) i = _
    rw [monomial, lp.single_apply, coeff_single, Finsupp.single_apply, Pi.single_apply]
    have he : g⁻¹ * i = k ↔ g = i * k⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
    by_cases h : g = i * k⁻¹
    · simp [h]
    · simp [h, mt he.mp h]
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

include hρ in
theorem iso : Isometry ρ := NonUnitalStarAlgHom.isometry ρ.toNonUnitalStarAlgHom hρ

include hρ in
theorem in_range (g : G) (T : Cross ρ G) : block ρ 1 g⁻¹ T ∈ Set.range ρ := by
  refine (dense ρ).induction_on T ?_ ?_
  · exact (iso ρ hρ).isClosedEmbedding.isClosed_range.preimage (continuous_block ρ 1 g⁻¹)
  · intro x
    rw [block_embed]
    exact Set.mem_range_self _

def fourier (g : G) : Cross ρ G →L[ℂ] A where
  toFun T := (in_range ρ hρ g T).choose
  map_add' X Y := by
    apply hρ
    rw [map_add, (in_range ρ hρ g (X+Y)).choose_spec, (in_range ρ hρ g X).choose_spec,
      (in_range ρ hρ g Y).choose_spec]
    rfl
  map_smul' c X := by
    apply hρ
    rw [map_smul, (in_range ρ hρ g (c • X)).choose_spec, (in_range ρ hρ g X).choose_spec]
    rfl
  cont := by
    apply (iso ρ hρ).isEmbedding.continuous_iff.mpr
    exact (continuous_block ρ 1 g⁻¹).congr fun T => (in_range ρ hρ g T).choose_spec.symm

theorem fourier_embed (g : G) (x : SkewMonoidAlgebra A G) :
    fourier ρ hρ g (embed ρ x) = x.coeff g := by
  apply hρ
  exact (in_range ρ hρ g (embed ρ x)).choose_spec.trans (by simp [block_embed])

theorem blocks (i k : G) (T : Cross ρ G) :
    block ρ i k T = ρ (i⁻¹ • fourier ρ hρ (i*k⁻¹) T) := by
  refine (dense ρ).induction_on T ?_ ?_
  · exact isClosed_eq (continuous_block ρ i k)
      ((iso ρ hρ).continuous.comp ((map_continuous (act (A := A) i⁻¹)).comp
        (fourier ρ hρ (i*k⁻¹)).continuous))
  · intro x
    rw [block_embed, fourier_embed]
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

theorem separates (T : Cross ρ G) (hz : ∀ g, fourier ρ hρ g T = 0) : T = 0 := by
  apply Subtype.ext
  change T.val = (0 : Op (K G H))
  apply lp.ext_continuousLinearMap (by norm_num)
  intro k
  apply ContinuousLinearMap.ext
  intro v
  ext i
  have he : block ρ i k T = 0 := by rw [blocks ρ hρ, hz, smul_zero, map_zero]
  exact DFunLike.congr_fun he v

def concrete : FourierModel G A (Cross ρ G) where
  j := (embed ρ).toRingHom
  dense := dense ρ
  adjoint x := Subtype.ext (adjoint ρ x)
  c := fourier ρ hρ
  coeff := fourier_embed ρ hρ

variable [PartialOrder A] [StarOrderedRing A]

theorem faithful (T : Cross ρ G) :
    (concrete ρ hρ).E (star T * T) = 0 ↔ T = 0 := by
  refine ⟨((concrete ρ hρ).faithful_iff.mpr (separates ρ hρ)) T, ?_⟩
  rintro rfl
  simp
end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

def incl : A →⋆ₐ[ℂ] Cross ρ G where
  toFun a := embed ρ (single 1 a)
  map_one' := by rw [single_one_one, map_one]
  map_zero' := by simp
  map_mul' := by intros; rw [← map_mul, single_mul_single]; simp
  map_add' := by intros; rw [← map_add, single_add]
  commutes' c := (embed ρ).commutes c
  map_star' a := by
    have e : embed (G := G) ρ (adj (single 1 a)) = star (embed ρ (single 1 a)) :=
      Subtype.ext (adjoint ρ _)
    simpa using e

def unitaryAt (g : G) : Cross ρ G := embed ρ (single g 1)

theorem star_unitaryAt (g : G) : star (unitaryAt ρ g) = unitaryAt ρ g⁻¹ := by
  have e : embed ρ (adj (single g 1)) = star (embed ρ (single g 1)) :=
    Subtype.ext (adjoint ρ _)
  simpa [unitaryAt] using e.symm

abbrev expectation : Cross ρ G →L[ℂ] A := (concrete (G := G) ρ hρ).E

theorem expectation_embed (x : SkewMonoidAlgebra A G) :
    expectation (G := G) ρ hρ (embed ρ x) = x.coeff 1 := fourier_embed ρ hρ 1 x

theorem expectation_star (x : Cross ρ G) :
    expectation (G := G) ρ hρ (star x) = star (expectation (G := G) ρ hρ x) := by
  refine (dense (G := G) ρ).induction_on x (isClosed_eq
    ((expectation (G := G) ρ hρ).continuous.comp continuous_id.star)
    (expectation (G := G) ρ hρ).continuous.star) ?_
  intro y
  have e : embed ρ (adj y) = star (embed ρ y) := Subtype.ext (adjoint ρ y)
  rw [← e, expectation_embed, expectation_embed]
  simp

theorem equivariant (x : Cross ρ G) (g : G) :
    expectation (G := G) ρ hρ (unitaryAt ρ g * x * star (unitaryAt ρ g)) =
    g • expectation (G := G) ρ hρ x := by
  refine (dense (G := G) ρ).induction_on x (isClosed_eq ((expectation (G := G) ρ hρ).continuous.comp
    ((continuous_const.mul continuous_id).mul continuous_const))
    ((map_continuous (act (A := A) g)).comp (expectation (G := G) ρ hρ).continuous)) ?_
  intro y
  rw [star_unitaryAt, unitaryAt, unitaryAt, ← map_mul, ← map_mul,
      expectation_embed, expectation_embed]
  simp

theorem recovery (x : Cross ρ G) (g : G) :
    expectation (G := G) ρ hρ (x * star (unitaryAt ρ g)) = fourier ρ hρ g x := by
  refine (dense (G := G) ρ).induction_on x (isClosed_eq ((expectation (G := G) ρ hρ).continuous.comp
    (continuous_id.mul continuous_const)) (fourier ρ hρ g).continuous) ?_
  intro y
  rw [star_unitaryAt, unitaryAt, ← map_mul, expectation_embed, fourier_embed]
  simp

variable [PartialOrder A] [StarOrderedRing A]
local instance crossOrder : PartialOrder (Cross ρ G) := CStarAlgebra.spectralOrder _
local instance crossStarOrder : StarOrderedRing (Cross ρ G) := CStarAlgebra.spectralOrderedRing _

set_option maxHeartbeats 1500000

/-- The coefficient at the identity, bundled with positivity at every matrix level. -/
def cpExpectation : Cross ρ G →CP A where
  toLinearMap := (expectation (G := G) ρ hρ).toLinearMap
  map_cstarMatrix_nonneg' _ M hm :=
    MatrixTest.amplify (expectation (G := G) ρ hρ) (incl (G := G) ρ) (map_star (incl (G := G) ρ))
      (expectation_star ρ hρ) (fun _ hx => (concrete (G := G) ρ hρ).positive hx)
      ((concrete (G := G) ρ hρ).bimodular) M hm

include hρ
/-- Proposition 4.1.9 in the regular representation of a unital system.
The formula on finite Fourier sums determines the extension uniquely. -/
theorem proposition419 :
    ∃! E : Cross ρ G →CP A,
      (∀ x : SkewMonoidAlgebra A G, E (embed ρ x) = x.coeff 1) ∧
      E 1 = 1 ∧
      (∀ a, E (incl (G := G) ρ a) = a) ∧
      (∀ x a b, E (incl (G := G) ρ a * x * incl (G := G) ρ b) = a * E x * b) ∧
      (∀ x, ‖E x‖ ≤ ‖x‖) ∧
      (∀ x, E (star x * x) = 0 ↔ x = 0) ∧
      (∀ x g, E (unitaryAt ρ g * x * star (unitaryAt ρ g)) = g • E x) := by
  refine ⟨cpExpectation (G := G) ρ hρ, ⟨expectation_embed ρ hρ, (concrete (G := G) ρ hρ).unital,
    (concrete (G := G) ρ hρ).retract, (concrete (G := G) ρ hρ).bimodular,
    fun x => (concrete (G := G) ρ hρ).norm_coeff_le x 1, faithful ρ hρ, equivariant ρ hρ⟩, ?_⟩
  intro E he
  apply DFunLike.coe_injective
  exact (dense (G := G) ρ).equalizer (map_continuous E) (expectation (G := G) ρ hρ).continuous
    (funext fun x => (he.1 x).trans (expectation_embed ρ hρ x).symm)

end BrownOzawa41.Regular
end
#print axioms BrownOzawa41.Regular.separates
#print axioms BrownOzawa41.Regular.recovery
#print axioms BrownOzawa41.Regular.cpExpectation
#print axioms BrownOzawa41.Regular.proposition419
