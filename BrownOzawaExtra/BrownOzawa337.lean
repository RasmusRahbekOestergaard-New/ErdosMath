import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Brown and Ozawa, Proposition 3.3.7 — maximal tensor product
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

A completion is supplied by its dense canonical map j into a C*-algebra D.
The maximal norm is specified by its least-upper-bound formula over all
star homomorphisms into C*-algebras in a fixed universe. No extension
hypothesis is used. Neither the maps nor the algebras need be unital.
-/
noncomputable section
namespace BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u

variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]

def values (x : A ⊗[ℂ] B) : Set ℝ :=
  {r | ∃ (E : Type u) (_ : NonUnitalCStarAlgebra E)
    (ρ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), r = ‖ρ x‖}

structure IsMaxCompletion (j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) : Prop where
  dense : DenseRange j
  norm_lub : ∀ x, IsLUB (values x) ‖j x‖

variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

theorem contractive (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) (x : A ⊗[ℂ] B) :
    ‖π x‖ ≤ ‖j x‖ :=
  (h.norm_lub x).1 ⟨C, inferInstance, π, rfl⟩

/-- Pull back the distance along j to extend π as a continuous function. -/
private theorem extend_fn (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) :
    ∃ f : D → C, Continuous f ∧ ∀ x, f (j x) = π x := by
  let : PseudoMetricSpace (A ⊗[ℂ] B) := PseudoMetricSpace.induced j inferInstance
  have hi : IsUniformInducing j := ⟨rfl⟩
  have hu : UniformContinuous π := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    refine ⟨ε, he, fun x y hxy => ?_⟩
    change dist (j x) (j y) < ε at hxy
    rw [dist_eq_norm, ← map_sub] at hxy ⊢
    exact (contractive h π _).trans_lt hxy
  exact ⟨(hi.isDenseInducing h.dense).extend π,
    (uniformContinuous_uniformly_extend hi h.dense hu).continuous,
    (hi.isDenseInducing h.dense).extend_eq hu.continuous⟩

/-- Every algebraic star homomorphism has exactly one star homomorphic extension. -/
theorem universal (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ x, ψ (j x) = π x := by
  obtain ⟨f, hf, he⟩ := extend_fn h π
  let ψ : D →⋆ₙₐ[ℂ] C := {
    toFun := f
    map_zero' := by simpa using he 0
    map_add' := h.dense.induction_on₂
      (isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).add (hf.comp continuous_snd)))
      (fun x y => by change f (j x + j y) = f (j x) + f (j y); rw [← map_add, he, he, he, map_add])
    map_mul' := h.dense.induction_on₂
      (isClosed_eq (hf.comp (continuous_fst.mul continuous_snd))
        ((hf.comp continuous_fst).mul (hf.comp continuous_snd)))
      (fun x y => by rw [← map_mul, he, he, he, map_mul])
    map_smul' := fun c a => h.dense.induction_on a
      (isClosed_eq (hf.comp (continuous_const.smul continuous_id)) (continuous_const.smul hf))
      (fun x => by change f (c • j x) = c • f (j x); rw [← map_smul, he, he, map_smul])
    map_star' := fun a => h.dense.induction_on a
      (isClosed_eq (hf.comp continuous_id.star) hf.star)
      (fun x => by rw [← map_star, he, he, map_star]) }
  refine ⟨ψ, he, fun ρ hr => ?_⟩
  exact DFunLike.coe_injective (h.dense.equalizer (map_continuous ρ) (map_continuous ψ)
    (funext fun x => (hr x).trans (he x).symm))

omit h in
/-- The extension property also forces the maximal norm formula. -/
theorem characterization (hd : DenseRange j) :
    IsMaxCompletion j ↔ ∀ (E : Type u) [NonUnitalCStarAlgebra E]
      (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), ∃! ψ : D →⋆ₙₐ[ℂ] E, ∀ x, ψ (j x) = π x := by
  refine ⟨fun hm _ _ π => universal hm π, fun hu => ⟨hd, fun x => ⟨?_, ?_⟩⟩⟩
  · rintro _ ⟨E, i, ρ, rfl⟩
    obtain ⟨ψ, hp, _⟩ := hu E ρ
    rw [← hp x]
    exact NonUnitalStarAlgHom.norm_apply_le ψ _
  · exact fun _ hb => hb ⟨D, inferInstance, j, rfl⟩

omit h in
/-- Commuting ranges give a multiplicative, star-preserving tensor map. -/
def productMap (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C :=
  let L : A ⊗[ℂ] B →ₗ[ℂ] C := TensorProduct.lift
    { toFun := fun a => (LinearMap.mul ℂ C (α a)).comp (β : B →ₗ[ℂ] C)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have pure (a : A) (b : B) : L (a ⊗ₜ[ℂ] b) = α a * β b := rfl
  { toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_smul' := map_smul L
    map_star' := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [star_add, map_add, hx, hy]
      | tmul a b =>
        rw [TensorProduct.star_tmul, pure, pure, star_mul, ← map_star, ← map_star]
        exact (hc _ _).eq
    map_mul' := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x z hx hz => simp only [add_mul, map_add, hx, hz]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp only [mul_add, map_add, hy, hz]
        | tmul c d =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, pure, pure, pure, map_mul, map_mul,
            mul_assoc, ← mul_assoc (α c), (hc c b).eq, mul_assoc, mul_assoc] }

/-- Commuting star homomorphisms induce a unique map on the completion. -/
theorem commuting (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ a b, ψ (j (a ⊗ₜ[ℂ] b)) = α a * β b := by
  obtain ⟨ψ, he, hu⟩ := universal h (productMap α β hc)
  refine ⟨ψ, fun a b => he _, fun ρ hr => hu ρ ?_⟩
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact hr a b
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end BrownOzawa337
#print axioms BrownOzawa337.universal
#print axioms BrownOzawa337.characterization
#print axioms BrownOzawa337.commuting
