import Mathlib
import Definitions.Def_AsymSpecConn_flatRank
import Definitions.Def_AsymSpecConn_tensorPreorder

/-!
# Flattening ranks are spectral points of Strassen's asymptotic spectrum

For a field `K`, `k ≥ 2` and a leg `i : Fin k`, the `i`-flattening rank `R_i` (the rank of
`t` viewed as a linear map out of the dual of `V_i`, equivalently the dimension of the
`i`-support of `t`) is

* normalised: `R_i(0) = 0` and `R_i(⟨1⟩) = 1`;
* monotone under restriction;
* additive under direct sum: `R_i(s ⊕ t) = R_i(s) + R_i(t)`;
* multiplicative under the Kronecker product: `R_i(s ⊠ t) = R_i(s) · R_i(t)`.

Hence `R_i` is a monotone semiring homomorphism `S_K → ℝ≥0`, i.e. an element of Strassen's
asymptotic spectrum of `k`-tensors (`AsymSpecConn.flatRank_mem_spectrum`). These are
Strassen's "gauge points" (Strassen 1988, §3; Christandl–Vrana–Zuiddam 2023, Example 1.3).

The proof works with the *contraction map* `contr t : (⨂_{j ≠ i} V_j)^* → V_i`, whose range is
the `i`-support of `t` and whose rank equals the flattening rank. Direct sums split this range
as a product, and Kronecker products turn it into the tensor product of the two ranges.
-/

universe u

open PiTensorProduct TensorProduct Module

namespace StrassenSpectrum

/-! ## Linear algebra on two-fold tensors -/

section TwoFold

variable {K : Type u} [Field K]

/-- `g (Φ_t f) = f (Ψ_t g)` for the two flattenings of `t ∈ A ⊗ B`. -/
theorem tensorToDualHom_comm_apply {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (t : A ⊗[K] B) (f : Dual K A) (g : Dual K B) :
    g (MME.tensorToDualHom K A B t f) =
      f (MME.tensorToDualHom K B A (TensorProduct.comm K A B t) g) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The two flattenings of a finite-dimensional two-fold tensor have the same rank. -/
theorem finrank_range_tensorToDualHom_comm {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B]
    (t : A ⊗[K] B) :
    finrank K (LinearMap.range (MME.tensorToDualHom K B A (TensorProduct.comm K A B t))) =
      finrank K (LinearMap.range (MME.tensorToDualHom K A B t)) := by
  set Φ := MME.tensorToDualHom K A B t
  set Ψ := MME.tensorToDualHom K B A (TensorProduct.comm K A B t)
  have h : Φ.dualMap = (Module.evalEquiv K A).toLinearMap ∘ₗ Ψ := by
    ext g f
    simp only [LinearMap.dualMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact tensorToDualHom_comm_apply t f g
  rw [← LinearMap.finrank_range_dualMap_eq_finrank_range Φ, h, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq]

end TwoFold

/-! ## Pure functionals span the dual of a tensor product -/

section Pure

variable {K : Type u} [Field K] {ι : Type*} [Fintype ι]

theorem dualDistrib_surjective (M : ι → Type*) [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, FiniteDimensional K (M j)] :
    Function.Surjective (PiTensorProduct.dualDistrib (R := K) (M := M)) := fun y =>
  ⟨(PiTensorProduct.dualDistribEquiv (R := K) (M := M)).symm y,
    (PiTensorProduct.dualDistribEquiv (R := K) (M := M)).apply_symm_apply y⟩

/-- If, for every `j`, the functionals `gen j c` span `Dual (M j)`, then the pure functionals
`dualDistrib (⨂ⱼ gen j (c j))` span `Dual (⨂ⱼ M j)`. -/
theorem span_pure_dual_eq_top {M : ι → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, FiniteDimensional K (M j)] {γ : ι → Type*} (gen : ∀ j, γ j → Dual K (M j))
    (hgen : ∀ j, Submodule.span K (Set.range (gen j)) = ⊤) :
    Submodule.span K (Set.range fun c : (∀ j, γ j) =>
      PiTensorProduct.dualDistrib (R := K) (M := M) (tprod K fun j => gen j (c j))) = ⊤ := by
  have h1 := PiTensorProduct.submodule_span_eq_top (R := K) (g := fun j (c : γ j) => gen j c)
    hgen
  have h2 : Set.range (fun c : (∀ j, γ j) =>
      PiTensorProduct.dualDistrib (R := K) (M := M) (tprod K fun j => gen j (c j))) =
      PiTensorProduct.dualDistrib (R := K) (M := M) ''
        Set.range (fun c : (∀ j, γ j) => ⨂ₜ[K] j, gen j (c j)) := by
    rw [← Set.range_comp]; rfl
  rw [h2, ← Submodule.map_span, h1, Submodule.map_top, LinearMap.range_eq_top]
  exact dualDistrib_surjective M

/-- The range of a linear map out of `Dual (⨂ⱼ M j)` is spanned by its values on pure
functionals built from generators. -/
theorem range_eq_span_pure {M : ι → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, FiniteDimensional K (M j)] {γ : ι → Type*} (gen : ∀ j, γ j → Dual K (M j))
    (hgen : ∀ j, Submodule.span K (Set.range (gen j)) = ⊤) {E : Type*} [AddCommGroup E]
    [Module K E] (L : Dual K (⨂[K] j, M j) →ₗ[K] E) :
    LinearMap.range L = Submodule.span K (Set.range fun c : (∀ j, γ j) =>
      L (PiTensorProduct.dualDistrib (R := K) (M := M) (tprod K fun j => gen j (c j)))) := by
  rw [← Submodule.map_top, ← span_pure_dual_eq_top gen hgen, Submodule.map_span,
    ← Set.range_comp]
  rfl

omit [Fintype ι] in
/-- `PiTensorProduct.map` of a family with all components zero is zero (nonempty index). -/
theorem map_zero_family {M N : ι → Type*} [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)] (j₀ : ι) :
    PiTensorProduct.map (R := K) (fun j => (0 : M j →ₗ[K] N j)) = 0 := by
  ext v
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact MultilinearMap.map_coord_zero _ j₀ rfl

end Pure

/-! ## The contraction map along leg `i` -/

section Contraction

variable {K : Type u} [Field K] {k : ℕ} (hk : 2 ≤ k) (i : Fin k)

/-- Leg `i` as an element of the singleton block of `legSplit hk i`. -/
abbrev iS : ↥(AsymSpecConn.legSplit hk i).S := ⟨i, by simp [AsymSpecConn.legSplit]⟩

instance subsingleton_S : Subsingleton ↥(AsymSpecConn.legSplit hk i).S := by
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [AsymSpecConn.legSplit, Finset.mem_singleton] at ha hb
  subst ha hb
  rfl

theorem nonempty_Sc : Nonempty ↥(MME.Sc (AsymSpecConn.legSplit hk i)) :=
  let ⟨x, hx⟩ := (AsymSpecConn.legSplit hk i).hSc
  ⟨⟨x, hx⟩⟩

variable {V : Fin k → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- The contraction `(⨂_{j ≠ i} V_j)^* → V_i` of a tensor `t ∈ ⨂_j V_j`. Its range is the
`i`-support of `t`. -/
noncomputable def contr (t : ⨂[K] j, V j) :
    Dual K (⨂[K] j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), V j) →ₗ[K] V i :=
  (PiTensorProduct.subsingletonEquiv (R := K) (s := fun j : ↥(AsymSpecConn.legSplit hk i).S =>
      V j) (iS hk i)).toLinearMap ∘ₗ
    MME.tensorToDualHom K _ _
      (TensorProduct.comm K _ _ (MME.splitTensorEquiv (AsymSpecConn.legSplit hk i) t))

theorem contr_tprod (v : ∀ j, V j)
    (φ : Dual K (⨂[K] j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), V j)) :
    contr hk i (tprod K v) φ = φ (tprod K fun j => v j) • v i := by
  rw [contr, LinearMap.comp_apply, MME.splitTensorEquiv_tprod, TensorProduct.comm_tmul,
    MME.tensorToDualHom_tmul, map_smul, LinearEquiv.coe_coe,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem contr_add (s t : ⨂[K] j, V j) : contr hk i (s + t) = contr hk i s + contr hk i t := by
  unfold contr; rw [map_add, map_add, map_add, LinearMap.comp_add]

theorem contr_smul (c : K) (t : ⨂[K] j, V j) : contr hk i (c • t) = c • contr hk i t := by
  unfold contr; rw [map_smul, map_smul, map_smul, LinearMap.comp_smul]

theorem contr_zero : contr hk i (0 : ⨂[K] j, V j) = 0 := by
  unfold contr; rw [map_zero, map_zero, map_zero, LinearMap.comp_zero]

/-- Naturality of the contraction under leg-wise linear maps. -/
theorem contr_map {W : Fin k → Type u} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    (f : ∀ j, V j →ₗ[K] W j) (t : ⨂[K] j, V j)
    (φ : Dual K (⨂[K] j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), W j)) :
    contr hk i (PiTensorProduct.map f t) φ =
      f i (contr hk i t (φ ∘ₗ PiTensorProduct.map (fun j => f j.1))) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, PiTensorProduct.map_tprod, contr_smul, LinearMap.smul_apply,
      contr_tprod, LinearMap.coe_comp, Function.comp_apply]
  | add x y hx hy =>
    simp only [map_add, contr_add, LinearMap.add_apply, hx, hy]

variable [∀ j, FiniteDimensional K (V j)]

/-- The `i`-flattening rank is the rank of the contraction map. -/
theorem flatteningRank_eq_finrank_range_contr (X : MME.TensorObj K k) :
    AsymSpecConn.flatRank hk i X = finrank K (LinearMap.range (contr hk i X.t)) := by
  unfold AsymSpecConn.flatRank MME.flatteningRank MME.flatteningMap contr
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq, finrank_range_tensorToDualHom_comm]

/-- The range of the contraction is spanned by contractions against pure functionals. -/
theorem range_contr_eq_span (t : ⨂[K] j, V j) :
    LinearMap.range (contr hk i t) = Submodule.span K (Set.range fun
      g : (∀ j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), Dual K (V j)) =>
      contr hk i t (PiTensorProduct.dualDistrib (tprod K g))) :=
  range_eq_span_pure (M := fun j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)) => V j)
    (fun j (x : Dual K (V j)) => x) (fun j => by simp) _

end Contraction

/-! ## Direct sums -/

section ProdFinrank

theorem finrank_submodule_prod {K : Type u} [Field K] {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (U : Submodule K A) (W : Submodule K B)
    [FiniteDimensional K U] [FiniteDimensional K W] :
    finrank K (U.prod W) = finrank K U + finrank K W := by
  have h : U.prod W = LinearMap.range (LinearMap.prodMap U.subtype W.subtype) := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  rw [h, LinearMap.finrank_range_of_inj, Module.finrank_prod]
  exact Prod.map_injective.mpr ⟨U.injective_subtype, W.injective_subtype⟩

end ProdFinrank

/-! ## Additivity of the flattening rank along an arbitrary split -/

section GeneralSplit

variable {K : Type u} [Field K] {d : ℕ} (σ : MME.Split (Fin d))
  {V W : Fin d → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]

/-- The transposed flattening `(⨂_{Sᶜ} V)^* → ⨂_S V` of a tensor. -/
noncomputable def tflat (t : ⨂[K] j, V j) :
    Dual K (⨂[K] j : ↥(MME.Sc σ), V j) →ₗ[K] ⨂[K] j : ↥σ.S, V j :=
  MME.tensorToDualHom K _ _ (TensorProduct.comm K _ _ (MME.splitTensorEquiv σ t))

theorem tflat_tprod (v : ∀ j, V j) (φ : Dual K (⨂[K] j : ↥(MME.Sc σ), V j)) :
    tflat σ (tprod K v) φ = φ (tprod K fun j => v j) • tprod K (fun j : ↥σ.S => v j) := by
  rw [tflat, MME.splitTensorEquiv_tprod, TensorProduct.comm_tmul, MME.tensorToDualHom_tmul]

theorem tflat_add (s t : ⨂[K] j, V j) : tflat σ (s + t) = tflat σ s + tflat σ t := by
  unfold tflat; rw [map_add, map_add, map_add]

theorem tflat_smul (c : K) (t : ⨂[K] j, V j) : tflat σ (c • t) = c • tflat σ t := by
  unfold tflat; rw [map_smul, map_smul, map_smul]

theorem tflat_map (f : ∀ j, V j →ₗ[K] W j) (t : ⨂[K] j, V j)
    (φ : Dual K (⨂[K] j : ↥(MME.Sc σ), W j)) :
    tflat σ (PiTensorProduct.map f t) φ =
      PiTensorProduct.map (fun j : ↥σ.S => f j.1)
        (tflat σ t (φ ∘ₗ PiTensorProduct.map (fun j => f j.1))) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, PiTensorProduct.map_tprod, tflat_smul, LinearMap.smul_apply,
      tflat_tprod, LinearMap.coe_comp, Function.comp_apply]
  | add x y hx hy =>
    simp only [map_add, tflat_add, LinearMap.add_apply, hx, hy]

/-- The embedding `(⨂_S V) × (⨂_S W) → ⨂_S (V × W)`. -/
noncomputable def sumEmb : ((⨂[K] j : ↥σ.S, V j) × ⨂[K] j : ↥σ.S, W j) →ₗ[K]
    ⨂[K] j : ↥σ.S, (V j × W j) :=
  LinearMap.coprod (PiTensorProduct.map fun j => LinearMap.inl K (V j.1) (W j.1))
    (PiTensorProduct.map fun j => LinearMap.inr K (V j.1) (W j.1))

theorem sumEmb_injective : Function.Injective (sumEmb σ (K := K) (V := V) (W := W)) := by
  obtain ⟨j₀, hj₀⟩ := σ.hS
  let P : (⨂[K] j : ↥σ.S, (V j × W j)) →ₗ[K]
      ((⨂[K] j : ↥σ.S, V j) × ⨂[K] j : ↥σ.S, W j) :=
    LinearMap.prod (PiTensorProduct.map fun j => LinearMap.fst K (V j.1) (W j.1))
      (PiTensorProduct.map fun j => LinearMap.snd K (V j.1) (W j.1))
  have hc : ∀ {A B C : ↥σ.S → Type u} [∀ j, AddCommGroup (A j)] [∀ j, Module K (A j)]
      [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)] [∀ j, AddCommGroup (C j)]
      [∀ j, Module K (C j)] (f : ∀ j, A j →ₗ[K] B j) (g : ∀ j, B j →ₗ[K] C j) (x : ⨂[K] j, A j),
      PiTensorProduct.map g (PiTensorProduct.map f x) =
        PiTensorProduct.map (fun j => g j ∘ₗ f j) x := by
    intros; rw [PiTensorProduct.map_comp]; rfl
  have hP : ∀ x, P (sumEmb σ x) = x := by
    rintro ⟨a, b⟩
    simp only [P, sumEmb, LinearMap.coprod_apply, LinearMap.prod_apply, Function.prod, map_add, hc,
      Prod.mk_add_mk,
      LinearMap.fst_comp_inl, LinearMap.snd_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.snd_comp_inr, PiTensorProduct.map_id, map_zero_family (⟨j₀, hj₀⟩ : ↥σ.S),
      LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add]
  intro x y hxy
  rw [← hP x, ← hP y, hxy]

theorem range_tflat_sum (s : ⨂[K] j, V j) (t : ⨂[K] j, W j) :
    LinearMap.range (tflat σ (PiTensorProduct.map (fun j => LinearMap.inl K (V j) (W j)) s +
      PiTensorProduct.map (fun j => LinearMap.inr K (V j) (W j)) t)) =
      Submodule.map (sumEmb σ) ((LinearMap.range (tflat σ s)).prod (LinearMap.range (tflat σ t))) := by
  have key : ∀ φ, tflat σ (PiTensorProduct.map (fun j => LinearMap.inl K (V j) (W j)) s +
      PiTensorProduct.map (fun j => LinearMap.inr K (V j) (W j)) t) φ =
      sumEmb σ (tflat σ s (φ ∘ₗ PiTensorProduct.map (fun j => LinearMap.inl K (V j.1) (W j.1))),
       tflat σ t (φ ∘ₗ PiTensorProduct.map (fun j => LinearMap.inr K (V j.1) (W j.1)))) := by
    intro φ
    rw [tflat_add, LinearMap.add_apply, tflat_map, tflat_map]
    simp [sumEmb]
  obtain ⟨j₀, hj₀⟩ := σ.hSc
  apply le_antisymm
  · rintro _ ⟨φ, rfl⟩
    rw [key]
    exact ⟨_, ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩
  · rintro _ ⟨⟨a, b⟩, ⟨⟨ψ, hψ⟩, ⟨χ, hχ⟩⟩, rfl⟩
    refine ⟨ψ ∘ₗ PiTensorProduct.map (fun j => LinearMap.fst K (V j.1) (W j.1)) +
      χ ∘ₗ PiTensorProduct.map (fun j => LinearMap.snd K (V j.1) (W j.1)), ?_⟩
    rw [key]
    simp only [LinearMap.add_comp, LinearMap.comp_assoc, ← PiTensorProduct.map_comp,
      LinearMap.fst_comp_inl, LinearMap.snd_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.snd_comp_inr, PiTensorProduct.map_id,
      map_zero_family (⟨j₀, hj₀⟩ : ↥(MME.Sc σ)), LinearMap.comp_id,
      LinearMap.comp_zero, add_zero, zero_add]
    simp only at hψ hχ
    rw [hψ, hχ]

theorem flatteningRank_eq_finrank_range_tflat (X : MME.TensorObj K d) :
    MME.flatteningRank σ X = finrank K (LinearMap.range (tflat σ X.t)) := by
  unfold MME.flatteningRank MME.flatteningMap tflat
  rw [finrank_range_tensorToDualHom_comm]

/-- **Additivity of every flattening rank under direct sum**: for any split `σ` of the legs,
`FR_σ(X ⊕ Y) = FR_σ(X) + FR_σ(Y)`. -/
theorem flatteningRank_add (X Y : MME.TensorObj K d) :
    MME.flatteningRank σ (MME.TensorObj.add X Y) =
      MME.flatteningRank σ X + MME.flatteningRank σ Y := by
  rw [flatteningRank_eq_finrank_range_tflat, flatteningRank_eq_finrank_range_tflat,
    flatteningRank_eq_finrank_range_tflat]
  show finrank K (LinearMap.range (tflat σ (V := fun j => X.V j × Y.V j)
    (PiTensorProduct.map (fun j => LinearMap.inl K (X.V j) (Y.V j)) X.t +
      PiTensorProduct.map (fun j => LinearMap.inr K (X.V j) (Y.V j)) Y.t))) = _
  rw [range_tflat_sum, ← finrank_submodule_prod,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (sumEmb_injective σ) _).symm]

/-- **Additivity** for the `i`-flattening: `R_i(X ⊕ Y) = R_i(X) + R_i(Y)`. -/
theorem flatRank_add {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (X Y : MME.TensorObj K k) :
    AsymSpecConn.flatRank hk i (MME.TensorObj.add X Y) =
      AsymSpecConn.flatRank hk i X + AsymSpecConn.flatRank hk i Y :=
  flatteningRank_add _ X Y

end GeneralSplit

/-! ## Kronecker products -/

section Kronecker

variable {K : Type u} [Field K] {k : ℕ} (hk : 2 ≤ k) (i : Fin k)

theorem interchange_tprod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

variable {V W : Fin k → Type u} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]

/-- Contracting a Kronecker product against a product functional gives the tensor product of
the two contractions. -/
theorem contr_interchange (s : ⨂[K] j, V j) (t : ⨂[K] j, W j)
    (g : ∀ j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), Dual K (V j))
    (h : ∀ j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)), Dual K (W j)) :
    contr hk i (MME.interchange s t)
        (PiTensorProduct.dualDistrib (tprod K fun j =>
          TensorProduct.dualDistrib K (V j) (W j) (g j ⊗ₜ h j))) =
      contr hk i s (PiTensorProduct.dualDistrib (tprod K g)) ⊗ₜ[K]
        contr hk i t (PiTensorProduct.dualDistrib (tprod K h)) := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r' w =>
      simp only [map_smul, LinearMap.smul_apply, contr_smul, interchange_tprod, contr_tprod,
        PiTensorProduct.dualDistrib_apply, TensorProduct.dualDistrib_apply,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, Finset.prod_mul_distrib]
      congr 1
      ring_nf
    | add x y hx hy =>
      simp only [map_add, contr_add, LinearMap.add_apply, hx, hy, TensorProduct.tmul_add]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, contr_add, hx, hy, TensorProduct.add_tmul]

variable [∀ j, FiniteDimensional K (V j)] [∀ j, FiniteDimensional K (W j)]

theorem span_dualDistrib_tmul (A B : Type*) [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [FiniteDimensional K A] [FiniteDimensional K B] :
    Submodule.span K (Set.range fun p : Dual K A × Dual K B =>
      TensorProduct.dualDistrib K A B (p.1 ⊗ₜ p.2)) = ⊤ := by
  have h2 : Set.range (fun p : Dual K A × Dual K B =>
      TensorProduct.dualDistrib K A B (p.1 ⊗ₜ p.2)) =
      TensorProduct.dualDistrib K A B '' Set.range (fun p : Dual K A × Dual K B => p.1 ⊗ₜ p.2) := by
    rw [← Set.range_comp]; rfl
  have h3 : Set.range (fun p : Dual K A × Dual K B => p.1 ⊗ₜ[K] p.2) =
      {t | ∃ m n, m ⊗ₜ[K] n = t} := by
    ext t; simp [eq_comm]
  rw [h2, ← Submodule.map_span, h3, TensorProduct.span_tmul_eq_top, Submodule.map_top,
    LinearMap.range_eq_top]
  intro y
  exact ⟨(TensorProduct.dualDistribEquiv K A B).symm y,
    (TensorProduct.dualDistribEquiv K A B).apply_symm_apply y⟩

theorem range_contr_interchange (s : ⨂[K] j, V j) (t : ⨂[K] j, W j) :
    LinearMap.range (contr hk i (MME.interchange s t)) =
      Submodule.map₂ (TensorProduct.mk K (V i) (W i))
        (LinearMap.range (contr hk i s)) (LinearMap.range (contr hk i t)) := by
  rw [range_contr_eq_span hk i s, range_contr_eq_span hk i t, Submodule.map₂_span_span,
    range_eq_span_pure (M := fun j : ↥(MME.Sc (AsymSpecConn.legSplit hk i)) => V j ⊗[K] W j)
      (fun j (p : Dual K (V j) × Dual K (W j)) =>
        TensorProduct.dualDistrib K (V j) (W j) (p.1 ⊗ₜ p.2))
      (fun j => span_dualDistrib_tmul _ _)]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image2]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun j => (c j).1, rfl⟩, _, ⟨fun j => (c j).2, rfl⟩, ?_⟩
    exact (contr_interchange hk i s t _ _).symm
  · rintro ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨fun j => (g j, h j), contr_interchange hk i s t g h⟩

theorem finrank_map₂_mk {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (U : Submodule K A) (W : Submodule K B)
    [FiniteDimensional K U] [FiniteDimensional K W] :
    finrank K (Submodule.map₂ (TensorProduct.mk K A B) U W) = finrank K U * finrank K W := by
  have h : Submodule.map₂ (TensorProduct.mk K A B) U W =
      LinearMap.range (TensorProduct.map U.subtype W.subtype) := by
    rw [Submodule.map₂_eq_span_image2, TensorProduct.range_map_eq_span_tmul]
    congr 1
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  rw [h, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact TensorProduct.map_injective_of_flat_flat _ _ U.injective_subtype W.injective_subtype

/-- **Multiplicativity**: `R_i(X ⊠ Y) = R_i(X) · R_i(Y)`. -/
theorem flatRank_kron (X Y : MME.TensorObj K k) :
    AsymSpecConn.flatRank hk i (MME.TensorObj.kron X Y) =
      AsymSpecConn.flatRank hk i X * AsymSpecConn.flatRank hk i Y := by
  rw [flatteningRank_eq_finrank_range_contr, flatteningRank_eq_finrank_range_contr,
    flatteningRank_eq_finrank_range_contr]
  show finrank K (LinearMap.range (contr hk i (V := fun j => X.V j ⊗[K] Y.V j)
    (MME.interchange X.t Y.t))) = _
  rw [range_contr_interchange, finrank_map₂_mk]

end Kronecker

/-! ## Normalisation -/

section Normalisation

variable {K : Type u} [Field K] {k : ℕ} (hk : 2 ≤ k) (i : Fin k)

theorem flatRank_zeroObj : AsymSpecConn.flatRank hk i (MME.TensorObj.zeroObj : MME.TensorObj K k)
    = 0 := by
  rw [flatteningRank_eq_finrank_range_contr]
  have h0 : (MME.TensorObj.zeroObj : MME.TensorObj K k).t = 0 := rfl
  rw [h0, contr_zero, LinearMap.range_zero, finrank_bot]

theorem flatRank_diagObj (r : ℕ) :
    AsymSpecConn.flatRank hk i (MME.TensorObj.diagObj K k r) = r :=
  MME.flatteningRank_diag _ r

end Normalisation

end StrassenSpectrum

/-! ## The main theorem -/

namespace StrassenSpectrum

open scoped NNReal
open AsymSpecConn

/-- **Every flattening rank is a spectral point** (Strassen; §3, p.21 of Vrana–Zuiddam): for every
field `F`, `k ≥ 2` and leg `i`, the `i`-flattening rank `R_i`, as a function on `S_F`, is a
monotone semiring homomorphism to `ℝ≥0`. -/
theorem flatRank_mem_spectrum (F : Type*) [Field F] {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ∃ g ∈ Spectrum (MME.TensorQ F k) (tensorPreorder F hk),
      ∀ s : MME.TensorQ F k, g s = (flatRankQ hk i s : ℝ≥0) := by
  refine ⟨fun s => (flatRankQ hk i s : ℝ≥0), ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · show ((flatRank hk i MME.TensorObj.zeroObj : ℕ) : ℝ≥0) = 0
    rw [flatRank_zeroObj]; simp
  · have h1 : (1 : MME.TensorQ F k) = ((1 : ℕ) : MME.TensorQ F k) := Nat.cast_one.symm
    show ((flatRankQ hk i 1 : ℕ) : ℝ≥0) = 1
    rw [h1]
    show ((flatRank hk i (MME.TensorObj.diagObj F k 1) : ℕ) : ℝ≥0) = 1
    rw [flatRank_diagObj]; simp
  · intro s t
    induction s using Quotient.inductionOn with | _ X =>
    induction t using Quotient.inductionOn with | _ Y =>
    show ((flatRank hk i (MME.TensorObj.add X Y) : ℕ) : ℝ≥0) =
      ((flatRank hk i X : ℕ) : ℝ≥0) + ((flatRank hk i Y : ℕ) : ℝ≥0)
    rw [flatRank_add]; push_cast; rfl
  · intro s t
    induction s using Quotient.inductionOn with | _ X =>
    induction t using Quotient.inductionOn with | _ Y =>
    show ((flatRank hk i (MME.TensorObj.kron X Y) : ℕ) : ℝ≥0) =
      ((flatRank hk i X : ℕ) : ℝ≥0) * ((flatRank hk i Y : ℕ) : ℝ≥0)
    rw [flatRank_kron]; push_cast; rfl
  · intro s t hst
    induction s using Quotient.inductionOn with | _ X =>
    induction t using Quotient.inductionOn with | _ Y =>
    show ((flatRank hk i X : ℕ) : ℝ≥0) ≤ ((flatRank hk i Y : ℕ) : ℝ≥0)
    exact_mod_cast MME.flatteningRank_mono _ hst

end StrassenSpectrum
