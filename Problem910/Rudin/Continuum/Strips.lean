import Rudin.Continuum.Chart
import Rudin.Continuum.Sections

/-!
# Strips of sections, via the chart lemma

For a section `U` (over the links `[i, j + 1]` of stage `U.k`) every piece of the chart of
`[i, j + 1]` at depth `d` gives a section of stage `U.k + d`, the *piece section*; it is a strip
of `U`, and in the coordinates of `U` it is `(i, j + 1) × (H ∩ J)`, where `J` is the set of heights
of the piece.

* `subset_of_isStrip` (**S1**): a connected subset of a section `X` that meets a strip `X'` of `X`
  lies in `X'`.
* `subset_arc`: a connected subset of a section lies in one of its horizontal arcs.
* `exists_strip_forall_meets` and `exists_strip_disjoint_component`: the two facts used in
  Lemmas 1 and 2.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-! ### Generalities -/

theorem carrier_nonempty (U : Section Q) : U.carrier.Nonempty := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨y, hy⟩ := heights_nonempty U
  rw [carrier_eq]
  exact ⟨_, ⟨((U.i : ℝ) + 1 / 2, y), ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩⟩

theorem ends_subset (U : Section Q) : U.ends ⊆ closure U.carrier \ U.carrier :=
  union_subset inter_subset_left inter_subset_left

/-- **S1.** A connected subset of `X` meeting a strip `X'` of `X` lies in `X'`. -/
theorem subset_of_isStrip {X X' : Section Q} (h : X'.IsStrip X) {C : Set E} (hC : IsPreconnected C)
    (hCX : C ⊆ X.carrier) (hne : (C ∩ X'.carrier).Nonempty) : C ⊆ X'.carrier := by
  have hCI : C ⊆ Q.I := fun z hz => (hCX hz).1
  have key : C ⊆ interior X'.links ∪ (closure X'.carrier)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ closure X'.carrier
    · left
      by_contra hn
      have h1 : z ∈ X'.ends := by
        rw [← closure_diff_carrier]; exact ⟨hz', fun h => hn h.2⟩
      exact (ends_subset X (h.2 h1)).2 (hCX hz)
    · exact Or.inr hz'
  rcases isPreconnected_iff_subset_of_disjoint.1 hC _ _ isOpen_interior
      isClosed_closure.isOpen_compl key (by
        ext z
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
        intro hz hzi
        exact subset_closure ⟨hCI hz, hzi⟩) with h1 | h2
  · exact fun z hz => ⟨hCI hz, h1 hz⟩
  · obtain ⟨z, hzC, hzX⟩ := hne
    exact absurd (subset_closure hzX) (h2 hzC)

/-- The horizontal arc of `W` at height `y`. -/
def arc (W : Section Q) (y : ℝ) : Set E := (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ {y})

theorem arc_subset_carrier (W : Section Q) {y : ℝ} (hy : y ∈ heights W) : arc W y ⊆ W.carrier := by
  rw [carrier_eq]; exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hy))

theorem isPreconnected_arc (W : Section Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IsPreconnected (arc W y) :=
  (isPreconnected_Ioo.prod isPreconnected_singleton).image _
    ((stage W.k).emb.cont.mono (box_subset_rect W Ioo_subset_Icc_self (singleton_subset_iff.2 hy)))

/-- **A connected subset of a section lies in one horizontal arc.** -/
theorem subset_arc (W : Section Q) {C : Set E} (hC : IsPreconnected C) (hCW : C ⊆ W.carrier)
    {x y : ℝ} (hy : y ∈ heights W) (hxC : (stage W.k).φ (x, y) ∈ C)
    (hx : x ∈ Icc (W.i : ℝ) (W.j + 1)) : C ⊆ arc W y := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds W
  set φ := (stage W.k).φ
  have hinj := (stage W.k).emb.inj
  set X := Icc (W.i : ℝ) (W.j + 1)
  have hsub : X ×ˢ heights W ⊆ rect (stage W.k).L := box_subset_rect W subset_rfl (heights_subset_Icc W)
  -- two points of `C` have the same height
  have key : ∀ x₁ y₁ x₂ y₂, x₁ ∈ X → y₁ ∈ heights W → x₂ ∈ X → y₂ ∈ heights W →
      φ (x₁, y₁) ∈ C → φ (x₂, y₂) ∈ C → ¬ y₁ < y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h₁ h₂ hlt
    have hno : ¬ Icc y₁ y₂ ⊆ heights W := fun hs => by
      have hiX : (W.i : ℝ) ∈ X := ⟨le_rfl, by linarith⟩
      have := Islice_noInterval _ (Section.inRun W hiX hiX).good_left
        (y₁ := y₁) (y₂ := y₂) fun t ht => hs ht
      linarith
    obtain ⟨z, hz, hzH⟩ := not_subset.1 hno
    have hz₁ : y₁ < z := lt_of_le_of_ne hz.1 (fun h => hzH (h ▸ hy₁))
    have hz₂ : z < y₂ := lt_of_le_of_ne hz.2 (fun h => hzH (h.symm ▸ hy₂))
    set A := φ '' (X ×ˢ (heights W ∩ Iic z))
    set B := φ '' (X ×ˢ (heights W ∩ Ici z))
    have hcA : IsClosed A := ((isCompact_Icc.prod ((isCompact_heights W).inter_right
      isClosed_Iic)).image_of_continuousOn ((stage W.k).emb.cont.mono
        (fun p hp => hsub ⟨hp.1, hp.2.1⟩))).isClosed
    have hcB : IsClosed B := ((isCompact_Icc.prod ((isCompact_heights W).inter_right
      isClosed_Ici)).image_of_continuousOn ((stage W.k).emb.cont.mono
        (fun p hp => hsub ⟨hp.1, hp.2.1⟩))).isClosed
    have hCAB : C ⊆ A ∪ B := by
      intro q hq
      have := hCW hq
      rw [carrier_eq] at this
      obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩ := this
      rcases le_total y' z with h | h
      · exact Or.inl ⟨(x', y'), ⟨Ioo_subset_Icc_self hx', hy', h⟩, rfl⟩
      · exact Or.inr ⟨(x', y'), ⟨Ioo_subset_Icc_self hx', hy', h⟩, rfl⟩
    have hdisj : C ∩ (A ∩ B) = ∅ := by
      ext q
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro - ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, he⟩
      have := hinj (hsub ⟨hp₂.1, hp₂.2.1⟩) (hsub ⟨hp₁.1, hp₁.2.1⟩) he
      subst this
      exact hzH (le_antisymm (mem_Iic.1 hp₁.2.2) (mem_Ici.1 hp₂.2.2) ▸ hp₁.2.1)
    have hmemA : ∀ x' y', x' ∈ X → y' ∈ heights W → φ (x', y') ∈ A → y' ≤ z := by
      rintro x' y' hx' hy' ⟨p, hp, he⟩
      have := hinj (hsub ⟨hp.1, hp.2.1⟩) (hsub ⟨hx', hy'⟩) he
      subst this
      exact hp.2.2
    have hmemB : ∀ x' y', x' ∈ X → y' ∈ heights W → φ (x', y') ∈ B → z ≤ y' := by
      rintro x' y' hx' hy' ⟨p, hp, he⟩
      have := hinj (hsub ⟨hp.1, hp.2.1⟩) (hsub ⟨hx', hy'⟩) he
      subst this
      exact hp.2.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hcA hcB hCAB hdisj with h | h
    · linarith [hmemA _ _ hx₂ hy₂ (h h₂)]
    · linarith [hmemB _ _ hx₁ hy₁ (h h₁)]
  intro q hq
  have := hCW hq
  rw [carrier_eq] at this
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, rfl⟩ := this
  have h1 := key x y x' y' hx hy (Ioo_subset_Icc_self hx') hy' hxC hq
  have h2 := key x' y' x y (Ioo_subset_Icc_self hx') hy' hx hy hq hxC
  have : y' = y := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
  subst this
  exact ⟨(x', y'), ⟨hx', rfl⟩, rfl⟩

/-! ### Piece sections -/

theorem Section.mid_out (U : Section Q) : U.j < (stage U.k).m ∨ (stage U.k).m < U.i := by
  by_contra hc
  push Not at hc
  have := U.nobad _ hc.2 hc.1
  rcases mid_bad U.k with h | h | h
  · exact this.1 h
  · exact this.2.1 h
  · exact this.2.2 h

theorem Section.runI (U : Section Q) :
    RunI (stages (base planeHomeomorph) (U.k + 1)).L (stages (base planeHomeomorph) (U.k + 1)).m
      U.i (U.j + 1) := by
  have hL : U.j + 1 < (stage U.k).L := U.j_lt
  have hi := U.one_le_i
  have hij := U.i_le_j
  refine ⟨by omega, ?_⟩
  rcases Section.mid_out U with hm | hm
  · exact Or.inl ⟨hi, hm⟩
  · exact Or.inr ⟨hm, hL⟩

theorem Section.not_bad_links (U : Section Q) :
    Q.a ∉ U.links ∧ Q.b ∉ U.links ∧ Q.c ∉ U.links := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · obtain ⟨m, hm, hl⟩ := mem_iUnion₂.1 h
    have := U.nobad m hm.1 hm.2
    tauto

theorem stage_add (k d : ℕ) : stage (k + d) = stages (base planeHomeomorph) (k + 1 + d) := by
  show stages _ (k + d + 1) = _
  rw [Nat.add_right_comm]

theorem φ_add (k d : ℕ) :
    (stage (k + d)).φ = (stage k).φ ∘ comp (base planeHomeomorph) (k + 1) d := by
  rw [stage_add, φ_comp]

theorem cast_succ' (n : ℕ) : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; rfl

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem hor_mem_Icc' {x : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e) :
    pc.hor x ∈ Icc (U.i : ℝ) (U.j + 1) := by
  have := h.hor_mem_Icc hx; rwa [cast_succ'] at this

theorem hor_mem_Ioo' {x : ℝ} (hx : x ∈ Ioo (pc.c : ℝ) pc.e) :
    pc.hor x ∈ Ioo (U.i : ℝ) (U.j + 1) := by
  have := h.hor_mem_Ioo hx; rwa [cast_succ'] at this

theorem piece_link_subset {m : ℕ} (hm1 : pc.c ≤ m) (hm2 : m ≤ pc.e - 1) :
    (Q.Γ (U.k + d)).link m ⊆ U.links := by
  show (stage (U.k + d)).φ '' slink m ⊆ _
  rw [φ_add, image_comp, Section.links_eq]
  apply image_mono
  rintro _ ⟨p, hp, rfl⟩
  have hce := h.run.1
  have h1 : (pc.c : ℝ) ≤ m := by exact_mod_cast hm1
  have h2 : (m : ℝ) + 1 ≤ pc.e := by exact_mod_cast (show m + 1 ≤ pc.e by omega)
  have hpx : p.1 ∈ Icc (pc.c : ℝ) pc.e := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hpr := h.box_subset_rect ⟨hpx, hp.2⟩
  have hmap := comp_mapsTo _ (U.k + 1) d hpr
  rw [h.formula _ hpx _ hp.2] at hmap ⊢
  exact ⟨hor_mem_Icc' U h hpx, hmap.2⟩

/-- The section given by a piece of the chart of `U`. -/
def pieceSection : Section Q where
  k := U.k + d
  i := pc.c
  j := pc.e - 1
  one_le_i := by
    obtain ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h.run <;> omega
  i_le_j := by have := h.run.1; omega
  j_lt := by
    have h1 := h.run.e_lt (stages (base planeHomeomorph) (U.k + 1 + d)).lt
    have := h.run.1
    show pc.e - 1 + 1 < (stages (base planeHomeomorph) (U.k + d + 1)).L
    rw [Nat.add_right_comm]
    omega
  nobad m hm1 hm2 := by
    have hs := piece_link_subset U h hm1 hm2
    have := Section.not_bad_links U
    exact ⟨fun ha => this.1 (hs ha), fun hb => this.2.1 (hs hb), fun hc => this.2.2 (hs hc)⟩

theorem pieceSection_k : (pieceSection U h).k = U.k + d := rfl

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

theorem pieceSection_φ :
    (stage (pieceSection U h).k).φ = (stage U.k).φ ∘ comp (base planeHomeomorph) (U.k + 1) d :=
  φ_add U.k d

theorem mem_heights_pieceSection {y : ℝ} :
    y ∈ heights (pieceSection U h) ↔ ((pc.c : ℝ), y) ∈ Islice (base planeHomeomorph) (U.k + 1 + d) := by
  show ((pc.c : ℝ), y) ∈ Islice _ (U.k + d + 1) ↔ _
  rw [Nat.add_right_comm]

theorem pieceSection_links_subset : (pieceSection U h).links ⊆ U.links :=
  iUnion₂_subset fun _ hm => piece_link_subset U h hm.1 hm.2

theorem pieceSection_carrier_subset : (pieceSection U h).carrier ⊆ U.carrier :=
  inter_subset_inter_right _ (interior_mono (pieceSection_links_subset U h))

/-- A point of a piece section, in the coordinates of `U`. -/
theorem pieceSection_point {x y : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e)
    (hy : y ∈ heights (pieceSection U h)) :
    (stage (pieceSection U h).k).φ (x, y) = (stage U.k).φ (pc.hor x, pc.hgt y) ∧
      pc.hgt y ∈ heights U := by
  have hy01 := heights_subset_Icc _ hy
  refine ⟨by rw [pieceSection_φ, Function.comp_apply, h.formula _ hx _ hy01], ?_⟩
  have hI : (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1 + d) := by
    have hxX : x ∈ Icc ((pieceSection U h).i : ℝ) ((pieceSection U h).j + 1) := by
      rw [pieceSection_i, pieceSection_j]; exact hx
    have := (mem_Islice_iff (pieceSection U h) hxX).2 hy
    rwa [pieceSection_k, Nat.add_right_comm] at this
  exact (mem_Islice_iff U (hor_mem_Icc' U h hx)).1 (h.mem_Islice hx hy01 hI)

theorem pieceSection_carrier_sub :
    (pieceSection U h).carrier ⊆
      (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ (heights U ∩ pc.J)) := by
  rw [carrier_eq]
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [pieceSection_i, pieceSection_j] at hx
  obtain ⟨he, hH⟩ := pieceSection_point U h (Ioo_subset_Icc_self hx) hy
  rw [he]
  exact ⟨_, ⟨hor_mem_Ioo' U h hx, hH, Piece.mem_J (heights_subset_Icc _ hy)⟩, rfl⟩

theorem pieceSection_isStrip : (pieceSection U h).IsStrip U := by
  refine ⟨pieceSection_carrier_subset U h, ?_⟩
  rw [← closure_diff_carrier, ← closure_diff_carrier]
  intro z hz
  rw [frontier_carrier] at hz ⊢
  obtain ⟨x, y, hx, hy, rfl⟩ := hz
  rw [pieceSection_i, pieceSection_j] at hx
  have hxI : x ∈ Icc (pc.c : ℝ) pc.e := by
    have := h.run.1
    have : (pc.c : ℝ) < pc.e := by exact_mod_cast this
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, this.le⟩
    · exact ⟨this.le, le_rfl⟩
  obtain ⟨he, hH⟩ := pieceSection_point U h hxI hy
  refine ⟨pc.hor x, pc.hgt y, ?_, hH, he⟩
  have hends := h.hor_ends
  rw [cast_succ'] at hends
  rcases hx with rfl | rfl
  · exact hends.1
  · exact hends.2

end piece

/-! ### The two facts -/

/-- If two sections meet, the first has a strip all of whose strips meet the second. -/
theorem exists_strip_forall_meets (V W : Section Q) (h : (V.carrier ∩ W.carrier).Nonempty) :
    ∃ X : Section Q, X.IsStrip V ∧
      ∀ X' : Section Q, X'.IsStrip X → (X'.carrier ∩ W.carrier).Nonempty := by
  obtain ⟨p, hpV, hpW⟩ := h
  have hpV' := hpV
  rw [carrier_eq] at hpV'
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ := hpV'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hpW.2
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
  refine ⟨pieceSection V hpi, pieceSection_isStrip V hpi, fun X' hX' => ?_⟩
  set X := pieceSection V hpi
  obtain ⟨q, hq⟩ := carrier_nonempty X'
  have hqX := hX'.1 hq
  have hqX' := hqX
  rw [carrier_eq] at hqX'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hqe⟩ := hqX'
  have hy01 := heights_subset_Icc X hy
  have hC := subset_of_isStrip hX' (isPreconnected_arc X hy01) (arc_subset_carrier X hy)
    ⟨q, ⟨(x, y), ⟨hx, rfl⟩, hqe⟩, hq⟩
  obtain ⟨xs, hxs, hxse⟩ := hpi.exists_hor_eq (by rw [cast_succ']; exact hx₀)
  have hxs' : xs ∈ Ioo (X.i : ℝ) (X.j + 1) := by
    rw [pieceSection_i, pieceSection_j]; exact hxs
  have hz : (stage X.k).φ (xs, y) ∈ X'.carrier := hC ⟨(xs, y), ⟨hxs', rfl⟩, rfl⟩
  refine ⟨_, hz, hz.1, ?_⟩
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

/-- The arc of `W` at height `y` meets `U` in finitely many horizontal arcs of `U`. -/
theorem exists_finite_heights (U W : Section Q) {y : ℝ} (hy : y ∈ heights W) :
    ∃ F : Finset ℝ, arc W y ∩ U.carrier ⊆
      (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ (heights U ∩ (F : Set ℝ))) := by
  classical
  have hy01 := heights_subset_Icc W hy
  rcases le_total U.k W.k with hk | hk
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hab := Section.runI U
    refine ⟨((pieces (base planeHomeomorph) (U.k + 1) U.i (U.j + 1) d).map
      (fun pc => pc.hgt y)).toFinset, ?_⟩
    rintro q ⟨⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩, hqU⟩
    rw [carrier_eq] at hqU
    obtain ⟨⟨x', y''⟩, ⟨hx', hy''⟩, he⟩ := hqU
    have hxr : (x, y') ∈ rect (stages (base planeHomeomorph) (U.k + 1 + d)).L := by
      have := box_subset_rect W Ioo_subset_Icc_self (singleton_subset_iff.2 hy01) ⟨hx, rfl⟩
      rwa [hd, stage_add] at this
    have hφ : (stage W.k).φ = (stage U.k).φ ∘ comp (base planeHomeomorph) (U.k + 1) d := by
      rw [hd, φ_add]
    rw [hφ, Function.comp_apply] at he
    have hinj := (stage U.k).emb.inj
    have hceq := hinj (box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx', hy''⟩)
      (comp_mapsTo _ (U.k + 1) d hxr) he
    obtain ⟨pc, hpc, hxc⟩ := exists_piece hab d (x, y') hxr (by
      rw [← hceq, cast_succ']; exact Ioo_subset_Icc_self hx')
    have hpi := isPiece_of_mem hab d pc hpc
    rw [hpi.formula _ hxc _ hy01] at hceq
    refine ⟨(x', y''), ⟨hx', hy'', ?_⟩, ?_⟩
    · simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
      exact ⟨pc, hpc, (Prod.mk.inj hceq).2.symm⟩
    · rw [he, hφ, Function.comp_apply]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hab := Section.runI W
    refine ⟨((pieces (base planeHomeomorph) (W.k + 1) W.i (W.j + 1) d).map
      (fun pc => pc.hinv y)).toFinset, ?_⟩
    rintro q ⟨⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩, hqU⟩
    rw [carrier_eq] at hqU
    obtain ⟨⟨x', y''⟩, ⟨hx', hy''⟩, he⟩ := hqU
    have hxr : (x', y'') ∈ rect (stages (base planeHomeomorph) (W.k + 1 + d)).L := by
      have := box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx', hy''⟩
      rwa [hd, stage_add] at this
    have hφ : (stage U.k).φ = (stage W.k).φ ∘ comp (base planeHomeomorph) (W.k + 1) d := by
      rw [hd, φ_add]
    have he' := he
    rw [hφ, Function.comp_apply] at he'
    have hinj := (stage W.k).emb.inj
    have hceq := hinj (comp_mapsTo _ (W.k + 1) d hxr)
      (box_subset_rect W Ioo_subset_Icc_self (singleton_subset_iff.2 hy01) ⟨hx, rfl⟩) he'
    obtain ⟨pc, hpc, hxc⟩ := exists_piece hab d (x', y'') hxr (by
      rw [hceq, cast_succ']; exact Ioo_subset_Icc_self hx)
    have hpi := isPiece_of_mem hab d pc hpc
    rw [hpi.formula _ hxc _ (heights_subset_Icc U hy'')] at hceq
    refine ⟨(x', y''), ⟨hx', hy'', ?_⟩, he⟩
    simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
    refine ⟨pc, hpc, ?_⟩
    rw [← (Prod.mk.inj hceq).2, Piece.hinv_hgt hpi.σ_ne hpi.P_pos.ne']

/-- Every section `U` has a strip missing a given component of another section `W`. -/
theorem exists_strip_disjoint_component (U W : Section Q) {x : E} (hx : x ∈ W.carrier) :
    ∃ V : Section Q, V.IsStrip U ∧ Disjoint V.carrier (connectedComponentIn W.carrier x) := by
  have hx' := hx
  rw [carrier_eq] at hx'
  obtain ⟨⟨x₁, y⟩, ⟨hx₁, hy⟩, rfl⟩ := hx'
  have hK := subset_arc W (isPreconnected_connectedComponentIn) (connectedComponentIn_subset _ _)
    hy (mem_connectedComponentIn hx) (Ioo_subset_Icc_self hx₁)
  obtain ⟨F, hF⟩ := exists_finite_heights U W hy
  have hab := Section.runI U
  obtain ⟨D, pc, hpc, -, hJF⟩ := exists_avoid hab F 0 _ (base_mem_pieces _ _ _)
  have hpi := isPiece_of_mem hab D pc hpc
  refine ⟨pieceSection U hpi, pieceSection_isStrip U hpi, Set.disjoint_left.2 fun q hqV hqK => ?_⟩
  have hqU := pieceSection_carrier_subset U hpi hqV
  obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂H, hy₂J⟩, rfl⟩ := pieceSection_carrier_sub U hpi hqV
  obtain ⟨⟨x₃, f⟩, ⟨hx₃, hfH, hf⟩, he⟩ := hF ⟨hK hqK, hqU⟩
  have hinj := (stage U.k).emb.inj
  have hr₂ := box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx₂, hy₂H⟩
  have hr₃ := box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx₃, hfH⟩
  have := hinj hr₃ hr₂ he
  rw [Prod.mk.injEq] at this
  exact Set.disjoint_left.1 hJF hy₂J (this.2 ▸ hf)

end Plane

end

end Erdos910.Rudin
