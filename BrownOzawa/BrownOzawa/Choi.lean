import BrownOzawa.Stinespring

/-!
# Completely positive maps on matrix algebras (Brown–Ozawa, Proposition 1.5.12)

A linear map `φ : Mₙ(ℂ) → A` into a C⋆-algebra is completely positive if and only if its Choi
matrix `[φ(e i j)]` is positive in `Mₙ(A)`. Equivalently, `φ ↦ [φ(e i j)]` is a bijection between
completely positive maps `Mₙ(ℂ) → A` and positive elements of `Mₙ(A)` (`BrownOzawa.choiEquiv`).
Example 1.5.13 is `BrownOzawa.isCompletelyPositive_ofChoi_mul_star`.

## Proof

The book takes a square root `[bᵢⱼ]` of the Choi matrix and a faithful representation of `A`,
and writes `φ` as a Stinespring dilation. Here the proof is algebraic and needs no representation.
The positive cones of `Mₙ(A)` and `Mₖ(Mₙ(ℂ))` are generated, as additive monoids, by the elements
`b⋆b` and `s⋆s`. For such generators,

  `φₖ(s⋆s) = ∑_{l,r,m} [c_{lrm}(p)⋆ c_{lrm}(q)]_{p,q}`, with `c_{lrm}(p) = ∑ᵢ (s_{lp})_{ri} b_{mi}`,

a sum of matrices `[c(p)⋆c(q)]`, each of which is `R⋆R` for a matrix `R` with one nonzero row.
-/

open scoped CStarAlgebra ComplexOrder

noncomputable section

namespace BrownOzawa

/-! ### Generalities on `CStarMatrix` -/

lemma CStarMatrix.sum_apply' {ι m B : Type*} [AddCommMonoid B] (s : Finset ι)
    (f : ι → CStarMatrix m m B) (p q : m) : (∑ x ∈ s, f x) p q = ∑ x ∈ s, f x p q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- The matrix `[c(p)⋆ c(q)]`. -/
def rankOne {ι B : Type*} [Star B] [Mul B] (c : ι → B) : CStarMatrix ι ι B :=
  CStarMatrix.ofMatrix fun p q => star (c p) * c q

lemma rankOne_apply {ι B : Type*} [Star B] [Mul B] (c : ι → B) (p q : ι) :
    rankOne c p q = star (c p) * c q := rfl

/-- A matrix of the form `[c(p)⋆ c(q)]` is positive. -/
lemma rankOne_nonneg {ι B : Type*} [Fintype ι] [DecidableEq ι] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (c : ι → B) : 0 ≤ rankOne c := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have : rankOne c = 0 := CStarMatrix.ext fun i => (IsEmpty.false i).elim
    rw [this]
  let R : CStarMatrix ι ι B := fun k j => if k = i₀ then c j else 0
  have : rankOne c = star R * R := by
    ext i j
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    simp [R, rankOne_apply]
  rw [this]
  exact star_mul_self_nonneg R

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Matrix units and the Choi matrix -/

/-- The matrix unit `e i j ∈ Mₙ(ℂ)`. -/
def matrixUnit (i j : n) : CStarMatrix n n ℂ := CStarMatrix.ofMatrix (Matrix.single i j 1)

lemma matrixUnit_apply (i j p q : n) :
    matrixUnit i j p q = if i = p ∧ j = q then 1 else 0 := by
  simp [matrixUnit, CStarMatrix.ofMatrix_apply, Matrix.single_apply]

lemma eq_sum_matrixUnit (T : CStarMatrix n n ℂ) : T = ∑ i, ∑ j, T i j • matrixUnit i j := by
  ext p q
  simp only [CStarMatrix.sum_apply']
  change T p q = ∑ i, ∑ j, T i j * matrixUnit i j p q
  simp [matrixUnit_apply, ite_and, Finset.sum_ite_eq']

/-- The Choi matrix `[φ(e i j)] ∈ Mₙ(A)`. -/
def choi (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : CStarMatrix n n A := fun i j => φ (matrixUnit i j)

/-- The linear map with Choi matrix `a`: `T ↦ ∑ᵢⱼ Tᵢⱼ aᵢⱼ`. -/
def ofChoi (a : CStarMatrix n n A) : CStarMatrix n n ℂ →ₗ[ℂ] A where
  toFun T := ∑ i, ∑ j, T i j • a i j
  map_add' S T := by
    simp only [← Finset.sum_add_distrib, ← add_smul]
    rfl
  map_smul' c T := by
    simp only [Finset.smul_sum, smul_smul, RingHom.id_apply]
    rfl

lemma ofChoi_apply (a : CStarMatrix n n A) (T : CStarMatrix n n ℂ) :
    ofChoi a T = ∑ i, ∑ j, T i j • a i j := rfl

@[simp]
lemma ofChoi_choi (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : ofChoi (choi φ) = φ := by
  refine LinearMap.ext fun T => ?_
  conv_rhs => rw [eq_sum_matrixUnit T]
  simp [ofChoi_apply, choi, map_sum, map_smul]

@[simp]
lemma choi_ofChoi (a : CStarMatrix n n A) : choi (ofChoi a) = a := by
  ext i j
  simp [choi, ofChoi_apply, matrixUnit_apply, ite_and]

lemma ofChoi_add (a b : CStarMatrix n n A) : ofChoi (a + b) = ofChoi a + ofChoi b := by
  refine LinearMap.ext fun T => ?_
  simp only [ofChoi_apply, LinearMap.add_apply, ← Finset.sum_add_distrib, ← smul_add]
  rfl

/-! ### Complete positivity -/

/-- `φ` is completely positive: `φₖ` is positive for every `k`. -/
def IsCompletelyPositive (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)), 0 ≤ M → 0 ≤ M.map φ

/-- The main computation: `φₖ(s⋆s)` for `φ` with Choi matrix `b⋆b`. -/
lemma map_ofChoi_star_mul_self_eq {ι : Type*} [Fintype ι] (b : CStarMatrix n n A)
    (s : CStarMatrix ι ι (CStarMatrix n n ℂ)) :
    (star s * s).map (ofChoi (star b * b)) =
      ∑ l : ι, ∑ r : n, ∑ m : n, rankOne (fun p => ∑ i, s l p r i • b m i) := by
  ext p q
  simp only [CStarMatrix.sum_apply', rankOne_apply, CStarMatrix.map_apply, ofChoi_apply, CStarMatrix.mul_apply,
    CStarMatrix.star_apply, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, Finset.sum_smul, Finset.smul_sum]
  simp only [← Fintype.sum_prod_type']
  let e : n × n × n × ι × n ≃ ι × n × n × n × n :=
    { toFun := fun x => (x.2.2.2.1, x.2.2.2.2, x.2.2.1, x.2.1, x.1)
      invFun := fun y => (y.2.2.2.2, y.2.2.2.1, y.2.2.1, y.1, y.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma isCompletelyPositive_ofChoi_of_nonneg {a : CStarMatrix n n A} (ha : 0 ≤ a) :
    IsCompletelyPositive (ofChoi a) := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    intro k M hM
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      rw [map_ofChoi_star_mul_self_eq]
      exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun r _ =>
        Finset.sum_nonneg fun m _ => rankOne_nonneg _
    | zero =>
      have : (0 : CStarMatrix (Fin k) (Fin k) (CStarMatrix n n ℂ)).map (ofChoi (star b * b)) = 0 :=
        CStarMatrix.ext fun i j => by
          change ofChoi (star b * b) 0 = 0
          exact map_zero _
      rw [this]
    | add y z _ _ hy hz =>
      have : (y + z).map (ofChoi (star b * b)) =
          y.map (ofChoi (star b * b)) + z.map (ofChoi (star b * b)) :=
        CStarMatrix.ext fun i j => by
          change ofChoi (star b * b) (y i j + z i j) = ofChoi _ (y i j) + ofChoi _ (z i j)
          exact map_add _ _ _
      rw [this]
      exact add_nonneg hy hz
  | zero =>
    intro k M _
    have : M.map (ofChoi (0 : CStarMatrix n n A)) = 0 :=
      CStarMatrix.ext fun i j => by simp [ofChoi_apply]
    rw [this]
  | add x y _ _ hx hy =>
    intro k M hM
    have : M.map (ofChoi (x + y)) = M.map (ofChoi x) + M.map (ofChoi y) :=
      CStarMatrix.ext fun i j => by rw [ofChoi_add]; rfl
    rw [this]
    exact add_nonneg (hx k M hM) (hy k M hM)

/-- The matrix `[e i j]ᵢⱼ ∈ Mₙ(Mₙ(ℂ))` is positive. -/
def matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ) := CStarMatrix.ofMatrix fun i j => matrixUnit i j

lemma matrixUnits_nonneg : 0 ≤ (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have : (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) = 0 :=
      CStarMatrix.ext fun i => (IsEmpty.false i).elim
    rw [this]
  have : (matrixUnits : CStarMatrix n n (CStarMatrix n n ℂ)) =
      rankOne fun p => matrixUnit i₀ p := by
    refine CStarMatrix.ext fun p q => CStarMatrix.ext fun x y => ?_
    rw [rankOne_apply, CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply]
    change matrixUnit p q x y = _
    simp only [matrixUnit_apply]
    simp [ite_and]
    split_ifs <;> simp_all
  rw [this]
  exact rankOne_nonneg _

/-- The completely positive map with a given positive Choi matrix. -/
def ofChoiCP (a : CStarMatrix n n A) (ha : 0 ≤ a) : CStarMatrix n n ℂ →CP A where
  toLinearMap := ofChoi a
  map_cstarMatrix_nonneg' := isCompletelyPositive_ofChoi_of_nonneg ha

/-- The Choi matrix of a completely positive map is positive. -/
theorem choi_nonneg (ψ : CStarMatrix n n ℂ →CP A) : 0 ≤ choi ψ.toLinearMap := by
  have h := ψ.map_cstarMatrix_nonneg _ (matrixUnits_nonneg (n := n))
  convert h using 1
  exact CStarMatrix.ext fun i j => rfl

/-- **Proposition 1.5.12**: a linear map `φ : Mₙ(ℂ) → A` is completely positive iff its Choi
matrix `[φ(e i j)]` is positive in `Mₙ(A)`. -/
theorem exists_cp_iff_choi_nonneg (φ : CStarMatrix n n ℂ →ₗ[ℂ] A) :
    (∃ ψ : CStarMatrix n n ℂ →CP A, ψ.toLinearMap = φ) ↔ 0 ≤ choi φ := by
  refine ⟨fun ⟨ψ, hψ⟩ => hψ ▸ choi_nonneg ψ, fun h => ⟨ofChoiCP (choi φ) h, ?_⟩⟩
  exact ofChoi_choi φ

/-- **Proposition 1.5.12**, as a bijection: `φ ↦ [φ(e i j)]` identifies completely positive maps
`Mₙ(ℂ) → A` with positive elements of `Mₙ(A)`. -/
def choiEquiv : (CStarMatrix n n ℂ →CP A) ≃ {a : CStarMatrix n n A // 0 ≤ a} where
  toFun ψ := ⟨choi ψ.toLinearMap, choi_nonneg ψ⟩
  invFun a := ofChoiCP a.1 a.2
  left_inv ψ := by
    refine DFunLike.ext _ _ fun T => ?_
    change ofChoi (choi ψ.toLinearMap) T = ψ T
    rw [ofChoi_choi]
    rfl
  right_inv a := Subtype.ext (choi_ofChoi a.1)

/-- **Example 1.5.13**: for `a₁, …, aₙ ∈ A`, the map with `e i j ↦ aᵢ aⱼ⋆` is completely
positive. -/
theorem isCompletelyPositive_ofChoi_mul_star (c : n → A) :
    IsCompletelyPositive (ofChoi (CStarMatrix.ofMatrix fun i j => c i * star (c j))) := by
  refine isCompletelyPositive_ofChoi_of_nonneg ?_
  have e : (rankOne fun i => star (c i)) = CStarMatrix.ofMatrix (fun i j => c i * star (c j)) :=
    CStarMatrix.ext fun p q => by simp [rankOne_apply]; rfl
  exact e ▸ rankOne_nonneg _

end BrownOzawa
