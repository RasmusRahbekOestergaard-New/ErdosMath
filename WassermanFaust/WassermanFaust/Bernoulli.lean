import HollandLeinhardt

/-!
# The dyad census of a Bernoulli random digraph

In the Bernoulli random digraph (Wasserman–Faust, Chapter 13; the directed Erdős–Rényi model) every
arc `i → j` with `i ≠ j` is present independently with the same probability `p`. Then each dyad
is mutual with probability `p²`, asymmetric with probability `2p(1-p)` and null with probability
`(1-p)²`, and different dyads are independent because they share no arcs.

We first prove a general corollary of Holland and Leinhardt's Theorem 14.2: if the
`k`-subgraphs are *homogeneous* (every `K` is of class `u` with the same probability `q(u)`) and
distinct subgraphs are independent, then

  `Var(H_u) = C(g,k) q(u)(1 - q(u))`  and  `Cov(H_u, H_v) = -C(g,k) q(u) q(v)`  (`u ≠ v`),

exactly as for a multinomial count. Applied to dyads in the Bernoulli digraph this gives the
moments of the whole dyad census:

* `E(M) = C(g,2) p²` and `Var(M) = C(g,2) p²(1 - p²)` for the number `M` of mutual dyads;
* `E(A) = C(g,2) 2p(1-p)` and `Var(A) = C(g,2) 2p(1-p)(1 - 2p(1-p))` for asymmetric dyads;
* `E(N) = C(g,2) (1-p)²` and `Var(N) = C(g,2) (1-p)²(1 - (1-p)²)` for null dyads;
* `Cov(M, A) = -C(g,2) p² 2p(1-p)`, and similarly for the other pairs.
-/

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

/-! ### Homogeneous, independent subgraphs -/

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

omit [IsProbabilityMeasure μ] in
lemma sum_pairs_of_indep (q : ι → ℝ)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P₂ μ cls K L u v = q u * q v) (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P₂ μ cls p.1 p.2 u v =
      ∑ K ∈ subsets V k, P₂ μ cls K K u v +
        (Fintype.card V).choose k * (((Fintype.card V).choose k - 1 : ℕ) * (q u * q v)) := by
  rw [sum_product]
  have : ∀ K ∈ subsets V k, ∑ L ∈ subsets V k, P₂ μ cls K L u v =
      P₂ μ cls K K u v + ((Fintype.card V).choose k - 1 : ℕ) * (q u * q v) := by
    intro K hK
    rw [← add_sum_erase _ _ hK, sum_congr rfl fun L hL => hP₂ K hK L (mem_of_mem_erase hL)
      (ne_of_mem_erase hL).symm u v, sum_const, card_erase_of_mem hK, card_powersetCard,
      card_univ, nsmul_eq_mul]
  rw [sum_congr rfl this, sum_add_distrib, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- **Homogeneous, independent subgraphs: variance.** If every `k`-subgraph is in class `u` with
probability `q u`, and the classes of distinct subgraphs are independent, then
`Var(H_u) = C(g,k) q(u)(1 - q(u))`. -/
theorem variance_H_of_indep (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P₂ μ cls K L u v = q u * q v) (u : ι) :
    Var[H k cls u; μ] = (Fintype.card V).choose k * (q u * (1 - q u)) := by
  rw [← covariance_self (memLp_H hcls u 2).aestronglyMeasurable.aemeasurable,
    covariance_eq_sub (memLp_H hcls u 2) (memLp_H hcls u 2), integral_H_mul_H hcls,
    integral_H hcls, sum_pairs_of_indep μ k cls q hP₂]
  have hdiag : ∀ K ∈ subsets V k, P₂ μ cls K K u u = q u := fun K hK => by
    rw [← hP K hK u]; simp only [P₂, P, and_self]
  rw [sum_congr rfl hdiag, sum_congr rfl fun K hK => hP K hK u, sum_const, card_powersetCard,
    card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose k) with h | h
  · simp [h]
  · rw [Nat.cast_sub h]; push_cast; ring

/-- **Homogeneous, independent subgraphs: covariance.** Under the same hypotheses,
`Cov(H_u, H_v) = -C(g,k) q(u) q(v)` for different classes `u ≠ v`. -/
theorem covariance_H_of_indep (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P₂ μ cls K L u v = q u * q v) {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = -((Fintype.card V).choose k * (q u * q v)) := by
  rw [covariance_eq_sub (memLp_H hcls u 2) (memLp_H hcls v 2), integral_H_mul_H hcls,
    integral_H hcls, integral_H hcls, sum_pairs_of_indep μ k cls q hP₂]
  have hdiag : ∀ K ∈ subsets V k, P₂ μ cls K K u v = 0 := fun K _ => by
    have : {ω | cls ω K = u ∧ cls ω K = v} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact huv
    simp only [P₂, this, measureReal_empty]
  rw [sum_congr rfl hdiag, sum_const_zero, sum_congr rfl fun K hK => hP K hK u,
    sum_congr rfl fun K hK => hP K hK v]
  simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose k) with h | h
  · simp [h]
  · rw [Nat.cast_sub h]; push_cast; ring

end Homogeneous

/-! ### Dyads -/

/-- The type of a dyad from its two arc indicators `i → j` and `j → i`. -/
def dyadOf (x y : Bool) : IsoClass 2 :=
  if x && y then dyadMutual else if x || y then dyadAsym else dyadNull

lemma dyadOf_comm (x y : Bool) : dyadOf x y = dyadOf y x := by
  cases x <;> cases y <;> rfl

lemma mk_eq_dyadOf : ∀ A : Digraph 2, (⟦A⟧ : IsoClass 2) = dyadOf (A 0 1) (A 1 0) := by
  decide

variable {g : ℕ}

/-- The dyad on `{a, b}` has the type given by the arcs `a → b` and `b → a`. -/
lemma subgraphClass_pair {Ω : Type*} (X : Ω → Fin g → Fin g → Bool) (ω : Ω) {a b : Fin g}
    (hab : a ≠ b) : subgraphClass 2 X ω {a, b} = dyadOf (X ω a b) (X ω b a) := by
  have hK : #({a, b} : Finset (Fin g)) = 2 := card_pair hab
  have h0 := orderEmbOfFin_mem ({a, b} : Finset (Fin g)) hK 0
  have h1 := orderEmbOfFin_mem ({a, b} : Finset (Fin g)) hK 1
  rw [mem_insert, mem_singleton] at h0 h1
  unfold subgraphClass induced
  rw [dif_pos hK, mk_eq_dyadOf]
  set e := ({a, b} : Finset (Fin g)).orderEmbOfFin hK
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp only [h0, h1] at hne ⊢
  · exact absurd rfl hne
  · exact dyadOf_comm _ _
  · exact absurd rfl hne

/-! ### The Bernoulli random digraph -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The arc indicators, indexed by ordered pairs of distinct nodes. -/
def arcs (X : Ω → Fin g → Fin g → Bool) : {x : Fin g × Fin g // x.1 ≠ x.2} → Ω → Bool :=
  fun x ω => X ω x.1.1 x.1.2

/-- The **Bernoulli random digraph**: the arcs `i → j` (`i ≠ j`) are independent, and each is
present with probability `p`. -/
structure IsBernoulli (μ : Measure Ω) (X : Ω → Fin g → Fin g → Bool) (p : ℝ) : Prop where
  measurable : ∀ i j, Measurable fun ω => X ω i j
  indep : iIndepFun (arcs X) μ
  prob : ∀ i j, i ≠ j → μ.real {ω | X ω i j = true} = p

/-- Probability of a dyad type when each arc is present with probability `p`. -/
noncomputable def dyadProb (p : ℝ) (u : IsoClass 2) : ℝ :=
  ∑ x ∈ ({x | dyadOf x.1 x.2 = u} : Finset (Bool × Bool)),
    (if x.1 then p else 1 - p) * (if x.2 then p else 1 - p)

lemma dyadProb_mutual (p : ℝ) : dyadProb p dyadMutual = p ^ 2 := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadMutual} : Finset (Bool × Bool)) =
    {(true, true)} by decide]
  simp [sq]

lemma dyadProb_asym (p : ℝ) : dyadProb p dyadAsym = 2 * p * (1 - p) := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadAsym} : Finset (Bool × Bool)) =
    {(true, false), (false, true)} by decide]
  rw [sum_pair (by decide)]; simp; ring

lemma dyadProb_null (p : ℝ) : dyadProb p dyadNull = (1 - p) ^ 2 := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadNull} : Finset (Bool × Bool)) =
    {(false, false)} by decide]
  simp [sq]

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

omit [IsProbabilityMeasure μ] in
lemma IsBernoulli.measurable_arcs (hX : IsBernoulli μ X p) (x) : Measurable (arcs X x) :=
  hX.measurable _ _

lemma IsBernoulli.prob_eq (hX : IsBernoulli μ X p) {i j : Fin g} (hij : i ≠ j) (s : Bool) :
    μ.real {ω | X ω i j = s} = if s then p else 1 - p := by
  cases s
  · have : {ω | X ω i j = false} = {ω | X ω i j = true}ᶜ := by ext; simp
    have hm : MeasurableSet {ω | X ω i j = true} := (hX.measurable i j) (measurableSet_singleton true)
    rw [this, probReal_compl_eq_one_sub hm, hX.prob i j hij]
    rfl
  · exact hX.prob i j hij

/-- Each dyad has type `u` with probability `dyadProb p u`. -/
lemma IsBernoulli.prob_dyad (hX : IsBernoulli μ X p) {a b : Fin g} (hab : a ≠ b)
    (u : IsoClass 2) :
    μ.real {ω | dyadOf (X ω a b) (X ω b a) = u} = dyadProb p u := by
  let Z : Ω → Bool × Bool := fun ω => (X ω a b, X ω b a)
  have hZ : Measurable Z := (hX.measurable a b).prodMk (hX.measurable b a)
  let T : Finset (Bool × Bool) := {x | dyadOf x.1 x.2 = u}
  have hset : {ω | dyadOf (X ω a b) (X ω b a) = u} = Z ⁻¹' ↑T := by ext ω; simp [Z, T]
  rw [hset, ← sum_measureReal_preimage_singleton T fun y _ => hZ (measurableSet_singleton y),
    dyadProb]
  refine sum_congr rfl fun x _ => ?_
  have hind : IndepFun (arcs X ⟨(a, b), hab⟩) (arcs X ⟨(b, a), hab.symm⟩) μ :=
    hX.indep.indepFun (by simp [hab])
  have hpre : Z ⁻¹' {x} = (arcs X ⟨(a, b), hab⟩) ⁻¹' {x.1} ∩ (arcs X ⟨(b, a), hab.symm⟩) ⁻¹' {x.2} := by
    ext ω; simp [Z, arcs, Prod.ext_iff]
  rw [hpre, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
    (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [← hX.prob_eq hab, ← hX.prob_eq hab.symm]
  rfl

/-- Every `2`-subset is a pair `{a, b}` with `a ≠ b`. -/
lemma exists_pair {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2) :
    ∃ a b, a ≠ b ∧ K = {a, b} :=
  card_eq_two.mp (mem_powersetCard.mp hK).2

lemma IsBernoulli.P_eq (hX : IsBernoulli μ X p) {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2)
    (u : IsoClass 2) : P μ (subgraphClass 2 X) K u = dyadProb p u := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  simp only [P, subgraphClass_pair X _ hab]
  exact hX.prob_dyad hab u

/-- Distinct dyads use disjoint sets of arcs, so they are independent. -/
lemma IsBernoulli.P₂_eq (hX : IsBernoulli μ X p) {K L : Finset (Fin g)}
    (hK : K ∈ subsets (Fin g) 2) (hL : L ∈ subsets (Fin g) 2) (hKL : K ≠ L) (u v : IsoClass 2) :
    P₂ μ (subgraphClass 2 X) K L u v = dyadProb p u * dyadProb p v := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  obtain ⟨c, d, hcd, rfl⟩ := exists_pair hL
  rw [← hX.P_eq hK u, ← hX.P_eq hL v]
  let I := {x : Fin g × Fin g // x.1 ≠ x.2}
  let S : Finset I := {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩}
  let T : Finset I := {⟨(c, d), hcd⟩, ⟨(d, c), hcd.symm⟩}
  have hST : Disjoint S T := by
    rw [disjoint_left]
    intro x hxS hxT
    simp only [S, T, mem_insert, mem_singleton] at hxS hxT
    apply hKL
    rcases hxS with rfl | rfl <;> rcases hxT with h | h <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val h)
    all_goals first | rfl | exact pair_comm _ _
  have hind := hX.indep.indepFun_finset S T hST hX.measurable_arcs
  have hab' : (⟨(a, b), hab⟩ : I) ∈ S := by simp [S]
  have hba' : (⟨(b, a), hab.symm⟩ : I) ∈ S := by simp [S]
  have hcd' : (⟨(c, d), hcd⟩ : I) ∈ T := by simp [T]
  have hdc' : (⟨(d, c), hcd.symm⟩ : I) ∈ T := by simp [T]
  have hEK : {ω | subgraphClass 2 X ω {a, b} = u} = (fun ω (i : S) => arcs X i ω) ⁻¹'
      {t | dyadOf (t ⟨_, hab'⟩) (t ⟨_, hba'⟩) = u} := by
    ext ω; simp [subgraphClass_pair X ω hab, arcs]
  have hEL : {ω | subgraphClass 2 X ω {c, d} = v} = (fun ω (i : T) => arcs X i ω) ⁻¹'
      {t | dyadOf (t ⟨_, hcd'⟩) (t ⟨_, hdc'⟩) = v} := by
    ext ω; simp [subgraphClass_pair X ω hcd, arcs]
  simp only [P₂, P]
  rw [show {ω | subgraphClass 2 X ω {a, b} = u ∧ subgraphClass 2 X ω {c, d} = v} =
      {ω | subgraphClass 2 X ω {a, b} = u} ∩ {ω | subgraphClass 2 X ω {c, d} = v} from rfl,
    hEK, hEL, measureReal_def, hind.measure_inter_preimage_eq_mul _ _
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet, ENNReal.toReal_mul]
  rfl

omit [IsProbabilityMeasure μ] in
lemma IsBernoulli.measurableSet (hX : IsBernoulli μ X p) (K : Finset (Fin g)) (u : IsoClass 2) :
    MeasurableSet {ω | subgraphClass 2 X ω K = u} :=
  measurableSet_subgraphClass hX.measurable K u

/-! ### The moments of the dyad census -/

/-- `E(H_u) = C(g,2) P(u)` for each dyad type `u`. -/
theorem IsBernoulli.mean (hX : IsBernoulli μ X p) (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * dyadProb p u := by
  rw [integral_H hX.measurableSet, sum_congr rfl fun K hK => hX.P_eq hK u, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `Var(H_u) = C(g,2) P(u)(1 - P(u))`: each dyad count is binomial. -/
theorem IsBernoulli.variance (hX : IsBernoulli μ X p) (u : IsoClass 2) :
    Var[H 2 (subgraphClass 2 X) u; μ] = g.choose 2 * (dyadProb p u * (1 - dyadProb p u)) := by
  rw [variance_H_of_indep μ 2 _ hX.measurableSet (dyadProb p) (fun K hK u => hX.P_eq hK u)
    (fun K hK L hL hKL u v => hX.P₂_eq hK hL hKL u v), Fintype.card_fin]

/-- `Cov(H_u, H_v) = -C(g,2) P(u) P(v)` for different dyad types: the census is multinomial. -/
theorem IsBernoulli.covariance (hX : IsBernoulli μ X p) {u v : IsoClass 2} (huv : u ≠ v) :
    cov[H 2 (subgraphClass 2 X) u, H 2 (subgraphClass 2 X) v; μ] =
      -(g.choose 2 * (dyadProb p u * dyadProb p v)) := by
  rw [covariance_H_of_indep μ 2 _ hX.measurableSet (dyadProb p) (fun K hK u => hX.P_eq hK u)
    (fun K hK L hL hKL u v => hX.P₂_eq hK hL hKL u v) huv, Fintype.card_fin]

/-- Mutual dyads: `E(M) = C(g,2) p²`. -/
theorem IsBernoulli.mean_mutual (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadMutual] = g.choose 2 * p ^ 2 := by
  rw [hX.mean, dyadProb_mutual]

/-- Mutual dyads: `Var(M) = C(g,2) p²(1 - p²)`. -/
theorem IsBernoulli.variance_mutual (hX : IsBernoulli μ X p) :
    Var[H 2 (subgraphClass 2 X) dyadMutual; μ] = g.choose 2 * (p ^ 2 * (1 - p ^ 2)) := by
  rw [hX.variance, dyadProb_mutual]

/-- Asymmetric dyads: `E(A) = C(g,2) 2p(1-p)`. -/
theorem IsBernoulli.mean_asym (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadAsym] = g.choose 2 * (2 * p * (1 - p)) := by
  rw [hX.mean, dyadProb_asym]

/-- Asymmetric dyads: `Var(A) = C(g,2) 2p(1-p)(1 - 2p(1-p))`. -/
theorem IsBernoulli.variance_asym (hX : IsBernoulli μ X p) :
    Var[H 2 (subgraphClass 2 X) dyadAsym; μ] =
      g.choose 2 * (2 * p * (1 - p) * (1 - 2 * p * (1 - p))) := by
  rw [hX.variance, dyadProb_asym]

/-- Null dyads: `E(N) = C(g,2) (1-p)²`. -/
theorem IsBernoulli.mean_null (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadNull] = g.choose 2 * (1 - p) ^ 2 := by
  rw [hX.mean, dyadProb_null]

/-- Null dyads: `Var(N) = C(g,2) (1-p)²(1 - (1-p)²)`. -/
theorem IsBernoulli.variance_null (hX : IsBernoulli μ X p) :
    Var[H 2 (subgraphClass 2 X) dyadNull; μ] = g.choose 2 * ((1 - p) ^ 2 * (1 - (1 - p) ^ 2)) := by
  rw [hX.variance, dyadProb_null]

/-- `Cov(M, A) = -C(g,2) p² · 2p(1-p)`. -/
theorem IsBernoulli.covariance_mutual_asym (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadMutual, H 2 (subgraphClass 2 X) dyadAsym; μ] =
      -(g.choose 2 * (p ^ 2 * (2 * p * (1 - p)))) := by
  rw [hX.covariance dyadMutual_ne_dyadAsym, dyadProb_mutual, dyadProb_asym]

/-- `Cov(M, N) = -C(g,2) p² (1-p)²`. -/
theorem IsBernoulli.covariance_mutual_null (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadMutual, H 2 (subgraphClass 2 X) dyadNull; μ] =
      -(g.choose 2 * (p ^ 2 * (1 - p) ^ 2)) := by
  rw [hX.covariance dyadMutual_ne_dyadNull, dyadProb_mutual, dyadProb_null]

/-- `Cov(A, N) = -C(g,2) 2p(1-p) (1-p)²`. -/
theorem IsBernoulli.covariance_asym_null (hX : IsBernoulli μ X p) :
    cov[H 2 (subgraphClass 2 X) dyadAsym, H 2 (subgraphClass 2 X) dyadNull; μ] =
      -(g.choose 2 * (2 * p * (1 - p) * (1 - p) ^ 2)) := by
  rw [hX.covariance dyadAsym_ne_dyadNull, dyadProb_asym, dyadProb_null]

end WassermanFaust
