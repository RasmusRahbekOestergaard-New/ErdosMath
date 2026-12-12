import Rudin.Continuum.StripG

/-!
# 1.5 (d): disjoint strips

For sections `U` and `V`, compare them in the chart of the coarser one, at the depth of the finer
one. The pieces of that chart have pairwise disjoint sets of heights (`J_eq_of_inter`), and a
point of `U ∩ V` lies in one piece, where the heights of `U` and of `V` correspond by the affine
height map of the piece.

* If `U` is coarser, `V` itself works (`inter_subset_of_le`).
* If `V` is coarser, the strips are the piece sections of `V` (`inter_subset_of_ge`).

In both cases, if `Z` is a strip of `U` and every strip of `Z` meets `Y`, then a point of
`Z ∩ Wₘ` outside `Y` gives a strip of `Z` close to it (`exists_strip_near`), which can meet `Wₘ`
only in the same piece, at heights close to the heights of the point, hence outside `Y`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

variable {E : Type} [MetricSpace E] {S₀ : Stage E}

theorem Piece.isCompact_J (pc : Piece) : IsCompact pc.J :=
  isCompact_Icc.image (by unfold Piece.hgt; fun_prop)

theorem IsPiece.abs_hgt_sub {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) (y y' : ℝ) :
    |pc.hgt y - pc.hgt y'| = |y - y'| / pc.P := by
  have hP := h.P_pos
  have : pc.hgt y - pc.hgt y' = pc.σ * (y - y') / pc.P := by simp only [Piece.hgt]; ring
  rw [this, abs_div, abs_mul, abs_of_pos hP]
  have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
  rw [hσ, one_mul]

/-- Distinct pieces of a chart have disjoint sets of heights. -/
theorem J_eq_of_inter {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∀ pc' ∈ pieces S₀ s a b d,
      (pc.J ∩ pc'.J).Nonempty → pc = pc' := by
  intro d
  induction d with
  | zero =>
    intro pc hpc pc' hpc' _
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hpc hpc'
    rw [hpc, hpc']
  | succ d ih =>
    intro pc hpc pc' hpc' hne
    obtain ⟨p, hp, hch⟩ := List.mem_flatMap.1 hpc
    obtain ⟨p', hp', hch'⟩ := List.mem_flatMap.1 hpc'
    have hpp : p = p' := ih p hp p' hp' (hne.mono (inter_subset_inter
      (J_child_subset _ hch) (J_child_subset _ hch')))
    subst hpp
    have hpi := isPiece_of_mem hab d p hp
    have hN := (nums_spec S₀ (s + d)).1.six_le
    have hd := Piece.disjoint_J_lanes (N := numN S₀ (s + d)) (by omega) (numU S₀ (s + d))
      (numK S₀ (s + d)) hpi.σ_ne hpi.P_pos.ne'
    unfold children at hch hch'
    split_ifs at hch hch'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch hch'
      rcases hch with rfl | rfl <;> rcases hch' with rfl | rfl
      · rfl
      · exact absurd hne (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
      · rw [inter_comm] at hne
        exact absurd hne (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
      · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch hch'
      rw [hch, hch']

end Chains

namespace Plane

open Chains
open RudinSeq (Section)

/-! ### Strips are unions of arcs over a closed set of heights -/

theorem strip_heights {U V : Section Q} (hV : V.IsStrip U) :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ heights U ∧
      V.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ K) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have haI : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  have hcont : ContinuousOn (fun t => (stage U.k).φ ((U.i : ℝ), t)) (heights U) :=
    (stage U.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => box_subset_rect U (singleton_subset_iff.2 haI) (heights_subset_Icc U)
        (show ((U.i : ℝ), t) ∈ _ from ⟨rfl, ht⟩))
  refine ⟨{t | t ∈ heights U ∧ (stage U.k).φ ((U.i : ℝ), t) ∈ V.ends},
    hcont.preimage_isClosed_of_isClosed (isCompact_heights U).isClosed
      ((isClosed_end₀ V).union (isClosed_end₁ V)), fun t ht => ht.1, ?_⟩
  ext w
  constructor
  · intro hw
    have hwU := hV.1 hw
    rw [carrier_eq] at hwU
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hwU
    refine ⟨(x, t), ⟨hx, ht, ?_⟩, rfl⟩
    rcases (strip_arc_of_mem hV ht hx hw).2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨⟨x, t⟩, ⟨hx, ht, hE⟩, rfl⟩
    exact (strip_arc_of_end hV ht haI hE).1 ⟨(x, t), ⟨hx, mem_singleton _⟩, rfl⟩

/-! ### Small strips around a point -/

/-- Around a point of a section there is a strip each point of which lies on a connected subset
of the strip that meets a given neighbourhood of the point. -/
theorem exists_strip_local (V : Section Q) {p : E} (hp : p ∈ V.carrier) {O : Set E}
    (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ X : Section Q, X.IsStrip V ∧ ∀ q ∈ X.carrier, ∃ C : Set E, IsPreconnected C ∧ q ∈ C ∧
      C ⊆ X.carrier ∧ (C ∩ O).Nonempty := by
  have hpV' := hp
  rw [carrier_eq] at hpV'
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ := hpV'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hpO
  have hrect : (x₀, y₀) ∈ rect (stage V.k).L :=
    box_subset_rect V Ioo_subset_Icc_self (heights_subset_Icc V) ⟨hx₀, hy₀⟩
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 (stage V.k).emb.cont _ hrect r hr
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 6 : ℝ) < 1 by norm_num)
  have hI : (x₀, y₀) ∈ Islice (base planeHomeomorph) (V.k + 1) :=
    (mem_Islice_iff V (Ioo_subset_Icc_self hx₀)).2 hy₀
  rw [← comp_Islice _ (V.k + 1) d] at hI
  obtain ⟨p', hp'I, hp'e⟩ := hI
  have hp'r := Islice_subset_rect _ _ hp'I
  have hab := Section.runI V
  obtain ⟨pc, hpc, hp'c⟩ := exists_piece hab d p' hp'r (by
    rw [hp'e, cast_succ']; exact Ioo_subset_Icc_self hx₀)
  have hpi := isPiece_of_mem hab d pc hpc
  have hform := hpi.formula p'.1 hp'c p'.2 hp'r.2
  rw [Prod.mk.eta, hp'e] at hform
  have hy₀' : y₀ = pc.hgt p'.2 := (Prod.mk.inj hform).2
  refine ⟨pieceSection V hpi, pieceSection_isStrip V hpi, fun q hq => ?_⟩
  set X := pieceSection V hpi
  have hq' := hq
  rw [carrier_eq] at hq'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hqe⟩ := hq'
  have hy01 := heights_subset_Icc X hy
  refine ⟨arc X y, isPreconnected_arc X hy01, ⟨(x, y), ⟨hx, rfl⟩, hqe⟩,
    arc_subset_carrier X hy, ?_⟩
  obtain ⟨xs, hxs, hxse⟩ := hpi.exists_hor_eq (by rw [cast_succ']; exact hx₀)
  have hxs' : xs ∈ Ioo (X.i : ℝ) (X.j + 1) := by
    rw [pieceSection_i, pieceSection_j]; exact hxs
  refine ⟨_, ⟨(xs, y), ⟨hxs', rfl⟩, rfl⟩, ?_⟩
  obtain ⟨heq, -⟩ := pieceSection_point V hpi (Ioo_subset_Icc_self hxs) hy
  rw [heq, hxse]
  apply hball
  rw [mem_ball]
  apply hcont
  · have := comp_mapsTo _ (V.k + 1) d
      (hpi.box_subset_rect (show (xs, y) ∈ _ from ⟨Ioo_subset_Icc_self hxs, hy01⟩))
    rwa [hpi.formula _ (Ioo_subset_Icc_self hxs) _ hy01, hxse] at this
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, hy₀']
    have h1 := hpi.abs_hgt_sub_le hy01 hp'r.2
    have h2 : 1 / pc.P ≤ (1 / 6 : ℝ) ^ d := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpi.scale
    exact max_lt hδ (by linarith)

/-- Around a point of a strip `Z` of `U` there is a strip of `Z` all of whose points have heights
(in the coordinates of `U`) close to that of the point. -/
theorem exists_strip_near {U Z : Section Q} (hZ : Z.IsStrip U) {x t : ℝ}
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (ht : t ∈ heights U)
    (hp : (stage U.k).φ (x, t) ∈ Z.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : Section Q, Z₀.IsStrip Z ∧ ∀ q ∈ Z₀.carrier, ∃ x'' ∈ Ioo (U.i : ℝ) (U.j + 1),
      ∃ t'' ∈ heights U, |t'' - t| < ε ∧ q = (stage U.k).φ (x'', t'') := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  set T := Ioo (t - ε) (t + ε) ∩ Ioo 0 1
  have hsub : Ioo (U.i : ℝ) (U.j + 1) ×ˢ T ⊆ orect (stage U.k).L := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩
  have hO := (stage U.k).emb.isOpen _ hsub (isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioo))
  have hpO : (stage U.k).φ (x, t) ∈ (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ T) :=
    ⟨(x, t), ⟨hx, ⟨by linarith, by linarith⟩, heights_subset_Ioo U ht⟩, rfl⟩
  obtain ⟨Z₀, hZ₀, hloc⟩ := exists_strip_local Z hp hO hpO
  refine ⟨Z₀, hZ₀, fun q hq => ?_⟩
  obtain ⟨C, hC, hqC, hCZ, w, hwC, hwO⟩ := hloc q hq
  have hqU := hZ.1 (hZ₀.1 hq)
  rw [carrier_eq] at hqU
  obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, rfl⟩ := hqU
  have hCarc := subset_arc U hC ((hCZ.trans hZ₀.1).trans hZ.1) ht'' hqC
    (Ioo_subset_Icc_self hx'')
  obtain ⟨⟨x₄, t₄⟩, ⟨hx₄, ht₄⟩, he₄⟩ := hCarc hwC
  rw [mem_singleton_iff] at ht₄
  subst ht₄
  obtain ⟨⟨x₅, t₅⟩, ⟨hx₅, ht₅⟩, he₅⟩ := hwO
  have := hinj (hsub ⟨hx₅, ht₅⟩ |> orect_subset_rect _)
    (box_subset_rect U Ioo_subset_Icc_self (singleton_subset_iff.2 (heights_subset_Icc U ht''))
      (show (x₄, t₄) ∈ _ from ⟨hx₄, rfl⟩)) (he₅.trans he₄.symm)
  simp only [Prod.mk.injEq] at this
  refine ⟨x'', hx'', t₄, ht'', ?_, rfl⟩
  rw [← this.2, abs_lt]
  exact ⟨by linarith [ht₅.1.1], by linarith [ht₅.1.2]⟩

/-! ### The two cases -/

/-- Coordinates of a point of a section `V` that lies in a coarser section `W`. -/
theorem coords_of_le {W V : Section Q} {d : ℕ} (hd : V.k = W.k + d) {x y : ℝ}
    (hx : x ∈ Ioo (V.i : ℝ) (V.j + 1)) (hy : y ∈ heights V)
    (hW : (stage V.k).φ (x, y) ∈ W.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (W.k + 1) W.i (W.j + 1) d,
      x ∈ Icc (pc.c : ℝ) pc.e ∧ pc.hor x ∈ Ioo (W.i : ℝ) (W.j + 1) ∧ pc.hgt y ∈ heights W ∧
      (stage V.k).φ (x, y) = (stage W.k).φ (pc.hor x, pc.hgt y) := by
  have hab := Section.runI W
  rw [carrier_eq] at hW
  obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he⟩ := hW
  have hxr : (x, y) ∈ rect (stages (base planeHomeomorph) (W.k + 1 + d)).L := by
    have := box_subset_rect V Ioo_subset_Icc_self (heights_subset_Icc V)
      (show (x, y) ∈ _ from ⟨hx, hy⟩)
    rwa [hd, stage_add] at this
  have hφ : (stage V.k).φ = (stage W.k).φ ∘ comp (base planeHomeomorph) (W.k + 1) d := by
    rw [hd, φ_add]
  have he' := he
  rw [hφ, Function.comp_apply] at he'
  have hceq := (stage W.k).emb.inj
    (box_subset_rect W Ioo_subset_Icc_self (heights_subset_Icc W) ⟨hx', ht'⟩)
    (comp_mapsTo _ _ d hxr) he'
  obtain ⟨pc, hpc, hxc⟩ := exists_piece hab d (x, y) hxr (by
    rw [← hceq, cast_succ']; exact Ioo_subset_Icc_self hx')
  have hpi := isPiece_of_mem hab d pc hpc
  rw [hpi.formula _ hxc _ (heights_subset_Icc V hy)] at hceq
  obtain ⟨h1, h2⟩ := Prod.mk.inj hceq
  refine ⟨pc, hpc, hxc, h1 ▸ hx', h2 ▸ ht', ?_⟩
  rw [hφ, Function.comp_apply, hpi.formula _ hxc _ (heights_subset_Icc V hy)]

theorem heights_eq_of_eq {W : Section Q} {x y x' y' : ℝ} (hx : x ∈ Icc (W.i : ℝ) (W.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (W.i : ℝ) (W.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (he : (stage W.k).φ (x, y) = (stage W.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage W.k).emb.inj
    (box_subset_rect W (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
      (show (x, y) ∈ _ from ⟨rfl, rfl⟩))
    (box_subset_rect W (singleton_subset_iff.2 hx') (singleton_subset_iff.2 hy')
      (show (x', y') ∈ _ from ⟨rfl, rfl⟩)) he
  exact Prod.mk.inj this

/-- **1.5 (d), when `U` is coarser than `V`.** -/
theorem inter_subset_of_le {U V Y Z : Section Q} (hk : U.k ≤ V.k) (hY : Y.IsStrip V)
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ V.carrier ⊆ Y.carrier := by
  classical
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hab := Section.runI U
  set L := pieces (base planeHomeomorph) (U.k + 1) U.i (U.j + 1) d
  obtain ⟨K, hKc, hKH, hYK⟩ := strip_heights hY
  rintro p ⟨hpZ, hpV⟩
  by_contra hpY
  have hpV' := hpV
  rw [carrier_eq] at hpV'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hpV'
  obtain ⟨pc, hpc, hxc, hhor, hht, heq⟩ := coords_of_le hd hx hy (hZ.1 hpZ)
  have hpi := isPiece_of_mem hab d pc hpc
  have hyK : y ∉ K := fun h => hpY (by rw [hYK]; exact ⟨_, ⟨hx, h⟩, rfl⟩)
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl y hyK
  set Cs := ⋃ pc' ∈ {pc' | pc' ∈ L ∧ pc' ≠ pc}, pc'.J
  have hCs : IsClosed Cs :=
    (L.finite_toSet.subset fun pc' h => h.1).isClosed_biUnion fun pc' _ => pc'.isCompact_J.isClosed
  have htC : pc.hgt y ∉ Cs := by
    intro h
    obtain ⟨pc', ⟨hpc', hne⟩, hJ⟩ := mem_iUnion₂.1 h
    exact hne (J_eq_of_inter hab d pc' hpc' pc hpc
      ⟨_, hJ, Piece.mem_J (heights_subset_Icc V hy)⟩)
  obtain ⟨r', hr', hrC⟩ := Metric.isOpen_iff.1 hCs.isOpen_compl _ htC
  have hP := hpi.P_pos
  set ε := min (r / pc.P) r'
  have hε : 0 < ε := lt_min (div_pos hr hP) hr'
  obtain ⟨Z₀, hZ₀, hnear⟩ := exists_strip_near hZ hhor hht (heq ▸ hpZ) hε
  obtain ⟨q, hqZ₀, hqY⟩ := hmeet Z₀ hZ₀
  obtain ⟨x'', hx'', t'', ht'', hdist, rfl⟩ := hnear q hqZ₀
  have hqU := hZ.1 (hZ₀.1 hqZ₀)
  rw [hYK] at hqY
  obtain ⟨⟨x₃, y₃⟩, ⟨hx₃, hy₃⟩, he₃⟩ := hqY
  obtain ⟨pc₂, hpc₂, hxc₂, hhor₂, hht₂, heq₂⟩ := coords_of_le hd hx₃ (hKH hy₃) (he₃ ▸ hqU)
  have hpi₂ := isPiece_of_mem hab d pc₂ hpc₂
  have ht'' : t'' = pc₂.hgt y₃ :=
    (heights_eq_of_eq (Ioo_subset_Icc_self hx'') (heights_subset_Icc U ht'')
      (Ioo_subset_Icc_self hhor₂) (heights_subset_Icc U hht₂) (he₃.symm.trans heq₂)).2
  have hpp : pc₂ = pc := by
    by_contra hne
    apply hrC (show pc₂.hgt y₃ ∈ ball (pc.hgt y) r' by
      rw [mem_ball, Real.dist_eq, ← ht'']
      exact lt_of_lt_of_le hdist (min_le_right _ _))
    exact mem_iUnion₂.2 ⟨pc₂, ⟨hpc₂, hne⟩, Piece.mem_J (heights_subset_Icc V (hKH hy₃))⟩
  subst hpp
  apply hrK (show y₃ ∈ ball y r from ?_) hy₃
  rw [mem_ball, Real.dist_eq]
  have h1 : |pc₂.hgt y₃ - pc₂.hgt y| < r / pc₂.P := by
    rw [← ht'']; exact lt_of_lt_of_le hdist (min_le_left _ _)
  rw [hpi.abs_hgt_sub] at h1
  exact (div_lt_div_iff_of_pos_right hP).1 h1

/-- **1.5 (d), when `V` is coarser than `U`**, for the piece sections of `V`. -/
theorem inter_subset_of_ge {U V Y Z : Section Q} {d : ℕ} (hd : U.k = V.k + d) {pc : Piece}
    (hpc : pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d)
    (hY : Y.IsStrip (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)))
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ (pieceSection V (isPiece_of_mem (Section.runI V) d pc hpc)).carrier ⊆
      Y.carrier := by
  have hab := Section.runI V
  have hpi := isPiece_of_mem hab d pc hpc
  set X := pieceSection V hpi
  have hXV := pieceSection_isStrip V hpi
  obtain ⟨K, hKc, hKH, hYK⟩ := strip_heights (hY.trans hXV)
  -- the height in `V` of a point of `U ∩ X`
  have hpiece : ∀ x t, x ∈ Ioo (U.i : ℝ) (U.j + 1) → t ∈ heights U →
      (stage U.k).φ (x, t) ∈ X.carrier → pc.hor x ∈ Ioo (V.i : ℝ) (V.j + 1) ∧
        pc.hgt t ∈ heights V ∧ (stage U.k).φ (x, t) = (stage V.k).φ (pc.hor x, pc.hgt t) := by
    intro x t hx ht hX
    obtain ⟨pc₁, hpc₁, -, hhor, hht, heq⟩ := coords_of_le hd hx ht (pieceSection_carrier_subset V hpi hX)
    obtain ⟨⟨x₅, y₅⟩, ⟨hx₅, hy₅H, hy₅J⟩, he₅⟩ := pieceSection_carrier_sub V hpi hX
    have h5 := heights_eq_of_eq (Ioo_subset_Icc_self hhor) (heights_subset_Icc V hht)
      (Ioo_subset_Icc_self hx₅) (heights_subset_Icc V hy₅H) (heq.symm.trans he₅.symm)
    have hp1 : pc₁ = pc := J_eq_of_inter hab d pc₁ hpc₁ pc hpc
      ⟨_, Piece.mem_J (heights_subset_Icc U ht), h5.2 ▸ hy₅J⟩
    subst hp1
    exact ⟨hhor, hht, heq⟩
  rintro p ⟨hpZ, hpX⟩
  by_contra hpY
  have hpU := hZ.1 hpZ
  rw [carrier_eq] at hpU
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hpU
  obtain ⟨hhor, hht, heq⟩ := hpiece x t hx ht hpX
  have hyK : pc.hgt t ∉ K := fun h => hpY (by rw [hYK, heq]; exact ⟨_, ⟨hhor, h⟩, rfl⟩)
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl _ hyK
  have hP := hpi.P_pos
  obtain ⟨Z₀, hZ₀, hnear⟩ := exists_strip_near hZ hx ht hpZ (mul_pos hr hP)
  obtain ⟨q, hqZ₀, hqY⟩ := hmeet Z₀ hZ₀
  obtain ⟨x'', hx'', t'', ht'', hdist, rfl⟩ := hnear q hqZ₀
  obtain ⟨hhor₂, hht₂, heq₂⟩ := hpiece x'' t'' hx'' ht'' (hY.1 hqY)
  rw [hYK] at hqY
  obtain ⟨⟨x₆, y₆⟩, ⟨hx₆, hy₆⟩, he₆⟩ := hqY
  have h6 := heights_eq_of_eq (Ioo_subset_Icc_self hhor₂) (heights_subset_Icc V hht₂)
    (Ioo_subset_Icc_self hx₆) (heights_subset_Icc V (hKH hy₆)) (heq₂.symm.trans he₆.symm)
  apply hrK (show pc.hgt t'' ∈ ball (pc.hgt t) r from ?_) (h6.2 ▸ hy₆)
  rw [mem_ball, Real.dist_eq, hpi.abs_hgt_sub, div_lt_iff₀ hP]
  exact hdist

/-! ### Piece sections cover a section -/

theorem pieceSection_mem_carrier (U : Section Q) {d : ℕ} {pc : Piece}
    (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc) {x y : ℝ}
    (hx : x ∈ Ioo (pc.c : ℝ) pc.e) (hI : (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1 + d)) :
    (stage (pieceSection U h).k).φ (x, y) ∈ (pieceSection U h).carrier := by
  rw [carrier_eq]
  have hxX : x ∈ Ioo ((pieceSection U h).i : ℝ) ((pieceSection U h).j + 1) := by
    rw [pieceSection_i, pieceSection_j]; exact hx
  refine ⟨(x, y), ⟨hxX, ?_⟩, rfl⟩
  have hI' : (x, y) ∈ Islice (base planeHomeomorph) ((pieceSection U h).k + 1) := by
    rw [pieceSection_k, Nat.add_right_comm]; exact hI
  exact (mem_Islice_iff _ (Ioo_subset_Icc_self hxX)).1 hI'

theorem exists_piece_mem (V : Section Q) (d : ℕ) {q : E} (hq : q ∈ V.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d,
      ∀ h : IsPiece (base planeHomeomorph) (V.k + 1) d V.i (V.j + 1) pc,
        q ∈ (pieceSection V h).carrier := by
  have hab := Section.runI V
  have hq' := hq
  rw [carrier_eq] at hq'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hq'
  have hI : (x, y) ∈ Islice (base planeHomeomorph) (V.k + 1) :=
    (mem_Islice_iff V (Ioo_subset_Icc_self hx)).2 hy
  rw [← comp_Islice _ (V.k + 1) d] at hI
  obtain ⟨p', hp'I, hp'e⟩ := hI
  have hp'r := Islice_subset_rect _ _ hp'I
  obtain ⟨pc, hpc, hp'c⟩ := exists_piece hab d p' hp'r (by
    rw [hp'e, cast_succ']; exact Ioo_subset_Icc_self hx)
  have hpi := isPiece_of_mem hab d pc hpc
  have hform := hpi.formula p'.1 hp'c p'.2 hp'r.2
  rw [Prod.mk.eta, hp'e] at hform
  obtain ⟨h1, -⟩ := Prod.mk.inj hform
  have hends := hpi.hor_ends
  rw [cast_succ'] at hends
  have hp'o : p'.1 ∈ Ioo (pc.c : ℝ) pc.e := by
    refine ⟨lt_of_le_of_ne hp'c.1 ?_, lt_of_le_of_ne hp'c.2 ?_⟩
    · intro hc
      rw [← hc] at h1
      rcases hends.1 with h | h <;> rw [h] at h1 <;> linarith [hx.1, hx.2]
    · intro hc
      rw [hc] at h1
      rcases hends.2 with h | h <;> rw [h] at h1 <;> linarith [hx.1, hx.2]
  refine ⟨pc, hpc, fun h => ?_⟩
  have := pieceSection_mem_carrier V h hp'o (by rw [Prod.mk.eta]; exact hp'I)
  rwa [pieceSection_φ, Function.comp_apply, Prod.mk.eta, hp'e] at this

/-- **1.5 (d).** For sections `U` and `V`, `V` has disjoint strips `V₁, …, Vₙ` covering `U ∩ V`,
such that: if `Y` is a strip of `Vₘ`, `Z` is a strip of `U`, and every strip of `Z` meets `Y`,
then `Z ∩ Vₘ = Z ∩ Y`. -/
theorem exists_disjoint_strips (U V : Section Q) :
    ∃ (n : ℕ) (W : Fin n → Section Q), (∀ m, (W m).IsStrip V) ∧
      Pairwise (fun m m' => Disjoint (W m).carrier (W m').carrier) ∧
      U.carrier ∩ V.carrier ⊆ ⋃ m, (W m).carrier ∧
      ∀ m (Y Z : Section Q), Y.IsStrip (W m) → Z.IsStrip U →
        (∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) →
        Z.carrier ∩ (W m).carrier = Z.carrier ∩ Y.carrier := by
  classical
  rcases le_total U.k V.k with hk | hk
  · refine ⟨1, fun _ => V, fun _ => RudinSeq.Section.IsStrip.refl V,
      fun m m' h => absurd (Subsingleton.elim m m') h,
      fun p hp => mem_iUnion.2 ⟨0, hp.2⟩, fun m Y Z hY hZ hmeet => ?_⟩
    exact Subset.antisymm (fun p hp => ⟨hp.1, inter_subset_of_le hk hY hZ hmeet hp⟩)
      (fun p hp => ⟨hp.1, hY.1 hp.2⟩)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hab := Section.runI V
    obtain ⟨D, hD⟩ : ∃ D : List Piece,
        D = (pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d).dedup := ⟨_, rfl⟩
    have hmem : ∀ m : Fin D.length,
        D.get m ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d := fun m =>
      List.mem_dedup.1 (hD ▸ List.get_mem D m)
    have hnd : D.Nodup := hD ▸ List.nodup_dedup _
    refine ⟨D.length, fun m => pieceSection V (isPiece_of_mem hab d _ (hmem m)),
      fun m => pieceSection_isStrip V _, ?_, ?_, fun m Y Z hY hZ hmeet => ?_⟩
    · intro m m' hmm
      have hne : D.get m ≠ D.get m' := fun h => hmm (List.nodup_iff_injective_get.1 hnd h)
      rw [Set.disjoint_left]
      intro q hq hq'
      obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁H, hy₁J⟩, he₁⟩ := pieceSection_carrier_sub V _ hq
      obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂H, hy₂J⟩, he₂⟩ := pieceSection_carrier_sub V _ hq'
      have := heights_eq_of_eq (Ioo_subset_Icc_self hx₁) (heights_subset_Icc V hy₁H)
        (Ioo_subset_Icc_self hx₂) (heights_subset_Icc V hy₂H) (he₁.trans he₂.symm)
      have hy : y₁ = y₂ := this.2
      subst hy
      exact hne (J_eq_of_inter hab d _ (hmem m) _ (hmem m') ⟨y₁, hy₁J, hy₂J⟩)
    · rintro q ⟨-, hqV⟩
      obtain ⟨pc, hpc, hq⟩ := exists_piece_mem V d hqV
      obtain ⟨m, hm⟩ := List.get_of_mem (show pc ∈ D by rw [hD]; exact List.mem_dedup.2 hpc)
      have key : ∀ (pc' : Piece)
          (hp' : pc' ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d),
          pc' = pc → q ∈ (pieceSection V (isPiece_of_mem hab d pc' hp')).carrier := by
        rintro pc' hp' rfl; exact hq _
      exact mem_iUnion.2 ⟨m, key _ (hmem m) hm⟩
    · exact Subset.antisymm (fun p hp => ⟨hp.1, inter_subset_of_ge hd (hmem m) hY hZ hmeet hp⟩)
        (fun p hp => ⟨hp.1, hY.1 hp.2⟩)

end Plane

end

end Erdos910.Rudin
