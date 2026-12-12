import Rudin.Continuum.L3Step
import Rudin.Continuum.Prep

/-!
# Lemma 3

The steps of `L3Step.lean` are run along a sequence: the even steps take care of the points of
`A`, the odd steps of the pairs `(m, k)`. Let `D` be the part of `I` to the left of the leaves:
the points of `I` left of `i + r` in the coordinates of `U`, together with `(i, a) × C` for every
leaf `(a, b) × C` at every stage. `D` is open in `I`, and `T = closure D \ D` is the separating
set of Lemma 3.

* `T` lies in `U`, and over the heights of a leaf `(a, b) × C` it lies in `[a, b] × C`;
* so `T` misses `A`: the A-step for a point of `A` moves the leaf over its height to one side
  of it;
* and `T` is small near the points of `B` chosen in the B-steps; so every strip of `U` has a
  strip which, near `T`, lies close to a point of `B`, and hence misses `S` whenever `S` misses
  `B`. Lemma 2 then gives the conclusion.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-- A sequence built by dependent choice. -/
theorem exists_seq {α : Type*} {P : α → Prop} {R : ℕ → α → α → Prop} (x0 : α) (h0 : P x0)
    (h : ∀ n x, P x → ∃ y, P y ∧ R n x y) :
    ∃ f : ℕ → α, f 0 = x0 ∧ (∀ n, P (f n)) ∧ ∀ n, R n (f n) (f (n + 1)) := by
  let g : ℕ → {x // P x} := fun n => Nat.rec ⟨x0, h0⟩
    (fun n x => ⟨Classical.choose (h n x.1 x.2), (Classical.choose_spec (h n x.1 x.2)).1⟩) n
  exact ⟨fun n => (g n).1, rfl, fun n => (g n).2,
    fun n => (Classical.choose_spec (h n (g n).1 (g n).2)).2⟩

theorem isCompact_rect' (L : ℕ) : IsCompact (rect L) := isCompact_Icc.prod isCompact_Icc

set_option linter.unusedSectionVars false

section final

variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}

/-- The points of the plane, in the coordinates of `U`, to the left of the leaves. -/
def PD (U : Section Q) (r : ℝ) (f : ℕ → St) : Set (ℝ × ℝ) :=
  {p | p ∈ Islice (base planeHomeomorph) (U.k + 1) ∧
    (p.1 < U.i + r ∨ ∃ n, ∃ β ∈ (f n).L, p.1 < β.a ∧ p.2 ∈ β.C)}

/-- The separating set. -/
def TT (U : Section Q) (r : ℝ) (f : ℕ → St) : Set E :=
  closure ((stage U.k).φ '' PD U r f) \ (stage U.k).φ '' PD U r f

variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem anc {n m : ℕ} (hnm : n ≤ m) {Z : Box} (hZ : Z ∈ (f m).L) :
    ∃ β ∈ (f n).L, β.a ≤ Z.a ∧ Z.b ≤ β.b ∧ Z.C ⊆ β.C := by
  induction m, hnm using Nat.le_induction generalizing Z with
  | base => exact ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩
  | succ m hnm ih =>
    obtain ⟨β', hβ', h1, h2, h3⟩ := (hR m).1 Z hZ
    obtain ⟨β, hβ, h1', h2', h3'⟩ := ih hβ'
    exact ⟨β, hβ, h1'.trans h1, h2.trans h2', h3.trans h3'⟩

theorem pt_mono {n m : ℕ} (hnm : n ≤ m) {i : ℕ} {q : ℝ × ℝ} (h : (f n).pt i = some q) :
    (f m).pt i = some q := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih => exact (hR m).2 i q ih

/-- Leaves over a common height are ordered: the left end of one is left of the right end of
the other. -/
theorem leaf_order {n m : ℕ} {β Z : Box} (hβ : β ∈ (f n).L) (hZ : Z ∈ (f m).L) {y : ℝ}
    (hyβ : y ∈ β.C) (hyZ : y ∈ Z.C) : β.a ≤ Z.b := by
  rcases le_total n m with hnm | hmn
  · obtain ⟨γ, hγ, h1, -, h3⟩ := anc hr hI hR hnm hZ
    rw [(hI n).leaf_eq hβ hγ hyβ (h3 hyZ)]
    exact h1.trans ((hI m).ok Z hZ).2.1.le
  · obtain ⟨γ, hγ, -, h2, h3⟩ := anc hr hI hR hmn hβ
    have := (hI m).leaf_eq hZ hγ hyZ (h3 hyβ)
    subst this
    exact ((hI n).ok β hβ).2.1.le.trans h2

theorem PD_rel : ∃ O : Set (ℝ × ℝ), IsOpen O ∧
    PD U r f = Islice (base planeHomeomorph) (U.k + 1) ∩ O := by
  have hO : ∀ n, ∀ β ∈ (f n).L, ∃ O : Set ℝ, IsOpen O ∧ β.C = heights U ∩ O :=
    fun n β hβ => ((hI n).ok β hβ).2.2.2.exists_open
  choose! Oβ hOβ hCβ using hO
  refine ⟨{p | p.1 < U.i + r} ∪ ⋃ n, ⋃ β ∈ (f n).L, {p | p.1 < β.a} ∩ Prod.snd ⁻¹' Oβ n β,
    (isOpen_lt continuous_fst continuous_const).union (isOpen_iUnion fun n => isOpen_biUnion
      fun β hβ => (isOpen_lt continuous_fst continuous_const).inter
        ((hOβ n β hβ).preimage continuous_snd)), ?_⟩
  ext ⟨x, y⟩
  simp only [PD, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion, mem_preimage, exists_prop]
  constructor
  · rintro ⟨hp, h | ⟨n, β, hβ, hx, hy⟩⟩
    · exact ⟨hp, Or.inl h⟩
    · rw [hCβ n β hβ] at hy
      exact ⟨hp, Or.inr ⟨n, β, hβ, hx, hy.2⟩⟩
  · rintro ⟨hp, h | ⟨n, β, hβ, hx, hy⟩⟩
    · exact ⟨hp, Or.inl h⟩
    · refine ⟨hp, ?_⟩
      by_cases hxr : x < U.i + r
      · exact Or.inl hxr
      · push Not at hxr
        have hok := (hI n).ok β hβ
        have hyH : y ∈ heights U := (mem_Islice_iff U (x := x)
          ⟨by linarith, by linarith [hok.2.1, hok.2.2.1]⟩).1 hp
        exact Or.inr ⟨n, β, hβ, hx, by rw [hCβ n β hβ]; exact ⟨hyH, hy⟩⟩

theorem D_rel : ∃ O' : Set E, IsOpen O' ∧ (stage U.k).φ '' PD U r f = Q.I ∩ O' := by
  obtain ⟨O, hO, hPD⟩ := PD_rel hr hI hR
  have hIs := Islice_subset_rect (base planeHomeomorph) (U.k + 1)
  have hinj := (stage U.k).emb.inj
  have hK : IsCompact ((stage U.k).φ '' (rect (stage U.k).L \ O)) :=
    ((isCompact_rect' _).diff hO).image_of_continuousOn ((stage U.k).emb.cont.mono sdiff_subset)
  refine ⟨((stage U.k).φ '' (rect (stage U.k).L \ O))ᶜ, hK.isClosed.isOpen_compl, ?_⟩
  rw [I_eq U.k, hPD]
  ext z
  constructor
  · rintro ⟨p, ⟨hpI, hpO⟩, rfl⟩
    refine ⟨⟨p, hpI, rfl⟩, ?_⟩
    rintro ⟨p', ⟨hp'r, hp'O⟩, he⟩
    exact hp'O (hinj hp'r (hIs hpI) he ▸ hpO)
  · rintro ⟨⟨p, hpI, rfl⟩, hz⟩
    refine ⟨p, ⟨hpI, ?_⟩, rfl⟩
    by_contra hpO
    exact hz ⟨p, ⟨hIs hpI, hpO⟩, rfl⟩

theorem PD_le : closure (PD U r f) ⊆ {p | p.1 ≤ U.j + 1 - r} := by
  refine closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
  rintro ⟨x, y⟩ ⟨-, h | ⟨n, β, hβ, hx, -⟩⟩
  · have := (hI 0).cover
    obtain ⟨y₀, hy₀⟩ := heights_nonempty U
    obtain ⟨β, hβ, -⟩ := (hI 0).cover y₀ hy₀
    have := (hI 0).ok β hβ
    show x ≤ _
    linarith [(hI 0).lo β hβ, (hI 0).hi β hβ, this.2.1]
  · show x ≤ _
    linarith [(hI n).hi β hβ, ((hI n).ok β hβ).2.1]

theorem PD_sub : closure (PD U r f) ⊆ Islice (base planeHomeomorph) (U.k + 1) :=
  closure_minimal (fun _ h => h.1) (isClosed_Islice _ _)

theorem closure_D : closure ((stage U.k).φ '' PD U r f) ⊆
    (stage U.k).φ '' closure (PD U r f) := by
  have hsub := (PD_sub hr hI hR).trans (Islice_subset_rect (base planeHomeomorph) (U.k + 1))
  refine closure_minimal (image_mono subset_closure) ?_
  exact (((isCompact_rect' _).of_isClosed_subset isClosed_closure hsub).image_of_continuousOn
    ((stage U.k).emb.cont.mono hsub)).isClosed

/-- **The coordinates of `T`.** Over the heights of a leaf `(a, b) × C`, `T` lies in
`[a, b] × C`. -/
theorem mem_TT {z : E} (hz : z ∈ TT U r f) :
    ∃ x y, z = (stage U.k).φ (x, y) ∧ (U.i : ℝ) + r ≤ x ∧ x ≤ U.j + 1 - r ∧
      y ∈ heights U ∧ ∀ n, ∀ Z ∈ (f n).L, y ∈ Z.C → Z.a ≤ x ∧ x ≤ Z.b := by
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := closure_D hr hI hR hz.1
  have hpD : (x, y) ∉ PD U r f := fun h => hz.2 ⟨_, h, rfl⟩
  have hpI := PD_sub hr hI hR hp
  have hxle : x ≤ U.j + 1 - r := PD_le hr hI hR hp
  have hxge : (U.i : ℝ) + r ≤ x := by
    by_contra h; push Not at h; exact hpD ⟨hpI, Or.inl h⟩
  have hyH : y ∈ heights U := (mem_Islice_iff U (x := x) ⟨by linarith, by linarith⟩).1 hpI
  refine ⟨x, y, rfl, hxge, hxle, hyH, fun n Z hZ hyZ => ⟨?_, ?_⟩⟩
  · by_contra h; push Not at h; exact hpD ⟨hpI, Or.inr ⟨n, Z, hZ, h, hyZ⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨OZ, hOZ, hCZ⟩ := ((hI n).ok Z hZ).2.2.2.exists_open
    have hyO : y ∈ OZ := by rw [hCZ] at hyZ; exact hyZ.2
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hq⟩ := _root_.mem_closure_iff.1 hp
      ({q | Z.b < q.1} ∩ Prod.snd ⁻¹' OZ)
      ((isOpen_lt continuous_const continuous_fst).inter (hOZ.preimage continuous_snd)) ⟨h, hyO⟩
    simp only [mem_ofPred_eq, mem_preimage] at hx' hy'
    rcases hq.2 with h' | ⟨n', β, hβ, hxβ, hyβ⟩
    · linarith [(hI n).lo Z hZ, ((hI n).ok Z hZ).2.1]
    · have hy'Z : y' ∈ Z.C := by
        rw [hCZ]; exact ⟨((hI n').ok β hβ).2.2.2.1 hyβ, hy'⟩
      have := leaf_order hr hI hR hβ hZ hyβ hy'Z
      simp only at hxβ
      linarith

theorem TT_subset : TT U r f ⊆ U.carrier := by
  intro z hz
  obtain ⟨x, y, rfl, h1, h2, hy, -⟩ := mem_TT hr hI hR hz
  exact mem_carrier_of U ⟨by linarith, by linarith⟩ hy

theorem TT_sep : IsSeparator Q.I (TT U r f) := by
  obtain ⟨O', hO', hD⟩ := D_rel hr hI hR
  set D := (stage U.k).φ '' PD U r f with hDdef
  have hDI : D ⊆ Q.I := by rw [hD]; exact inter_subset_left
  have hIc : IsClosed Q.I := Q.isCompact_I.isClosed
  have hcDI : closure D ⊆ Q.I := closure_minimal hDI hIc
  have hTeq : TT U r f = closure D ∩ O'ᶜ := by
    ext z
    simp only [TT, ← hDdef, mem_sdiff, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hz, hzD⟩; exact ⟨hz, fun h => hzD (by rw [hD]; exact ⟨hcDI hz, h⟩)⟩
    · rintro ⟨hz, hzO⟩; exact ⟨hz, fun h => hzO (by rw [hD] at h; exact h.2)⟩
  rw [isSeparator_iff]
  refine ⟨by rw [hTeq]; exact isClosed_closure.inter hO'.isClosed_compl,
    fun z hz => hcDI hz.1, fun hpc => ?_⟩
  obtain ⟨y₀, hy₀⟩ := heights_nonempty U
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hz₀ : (stage U.k).φ ((U.i : ℝ), y₀) ∈ D :=
    ⟨_, ⟨(mem_Islice_iff U (x := U.i) ⟨le_rfl, by linarith⟩).2 hy₀, Or.inl (by
      show (U.i : ℝ) < U.i + r; linarith)⟩, rfl⟩
  have hz₁ : (stage U.k).φ ((U.j : ℝ) + 1, y₀) ∉ closure D := by
    intro h
    obtain ⟨p, hp, he⟩ := closure_D hr hI hR h
    have hpr := Islice_subset_rect (base planeHomeomorph) (U.k + 1) (PD_sub hr hI hR hp)
    have := (stage U.k).emb.inj hpr (mem_rect_U U ⟨by linarith, le_rfl⟩
      (heights_subset_Icc U hy₀)) he
    have hle := PD_le hr hI hR hp
    rw [this] at hle
    simp only [mem_ofPred_eq] at hle
    linarith
  obtain ⟨z, ⟨hzI, -⟩, hzO, hzc⟩ := hpc O' (closure D)ᶜ hO' isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases hzc : z ∈ closure D
      · left
        have : z ∈ D := by_contra fun h => hz.2 ⟨hzc, h⟩
        rw [hD] at this; exact this.2
      · exact Or.inr hzc)
    ⟨_, ⟨hDI hz₀, fun h => h.2 hz₀⟩, by rw [hD] at hz₀; exact hz₀.2⟩
    ⟨_, ⟨mem_I_of_heights U ⟨by linarith, le_rfl⟩ hy₀, fun h => hz₁ h.1⟩, hz₁⟩
  exact hzc (subset_closure (by rw [hD]; exact ⟨hzI, hzO⟩))

theorem TT_disj_A {eA : ℕ → E} (heA : A ⊆ range eA)
    (hTa : ∀ i, ATask A U (eA i) (f (2 * i + 1))) : Disjoint (TT U r f) A := by
  refine Set.disjoint_left.2 fun z hz hzA => ?_
  obtain ⟨x, y, rfl, h1, h2, hy, hkey⟩ := mem_TT hr hI hR hz
  obtain ⟨i, hi⟩ := heA hzA
  obtain ⟨Z, hZ, hyZ⟩ := (hI (2 * i + 1)).cover y hy
  have hx : x ∈ Ioo (U.i : ℝ) (U.j + 1) := ⟨by linarith, by linarith⟩
  exact hTa i (hi ▸ hzA) x y hi hx hy Z hZ hyZ (hkey _ Z hZ hyZ)

theorem TT_star (hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)))
    (hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)))
    {S : Set E} (hS : IsSeparator Q.I S) (hSB : Disjoint S B) {X : Section Q}
    (hX : X.IsStrip U) : ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ TT U r f ∩ S = ∅ := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨K, hKc, hKH, hXK⟩ := strip_heights hX
  have hKne : K.Nonempty := by
    obtain ⟨y, hy⟩ := heights_nonempty X
    obtain ⟨xi1, xij, -⟩ := Section.bounds X
    have : (stage X.k).φ (((X.i : ℝ) + (X.j + 1)) / 2, y) ∈ X.carrier := by
      rw [carrier_eq]; exact ⟨_, ⟨⟨by linarith, by linarith⟩, hy⟩, rfl⟩
    rw [hXK] at this
    obtain ⟨⟨_, t⟩, ⟨-, ht⟩, -⟩ := this
    exact ⟨t, ht⟩
  have hKrel : RelOpen U K := relOpen_of_region hKH le_rfl (by linarith) le_rfl isOpen_interior
    (by rw [← hXK]; rfl)
  obtain ⟨y, hyK⟩ := hKne
  obtain ⟨ε, hε, hεK⟩ := hKrel.mono_heights hyK
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show y - ε < y by linarith)
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn (show y < y + ε by linarith)
  obtain ⟨m, hm⟩ := hΩ q₁ q₂
  have hOm : Om Ω m = Ioo (q₁ : ℝ) q₂ := by simp only [Om, hm]
  have hOmK : heights U ∩ Om Ω m ⊆ K := fun t ht => by
    rw [hOm] at ht
    exact hεK ⟨ht.1, by linarith [ht.2.1], by linarith [ht.2.2]⟩
  have hne : heights U ∩ Om Ω m ≠ ∅ :=
    nonempty_iff_ne_empty.1 ⟨y, hKH hyK, by rw [hOm]; exact ⟨hq₁', hq₂⟩⟩
  obtain ⟨x₀, y₀, hpt₀, -⟩ := (hTb m 0).resolve_left hne
  obtain ⟨hqB, -, -⟩ := (hI _).ptB m x₀ y₀ hpt₀
  have hqS : (stage U.k).φ (x₀, y₀) ∉ S := fun h => Set.disjoint_left.1 hSB h hqB
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hS.1.isOpen_compl _ hqS
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hρ
  obtain ⟨x', y', hpt', Z, hZ, hZne, hZΩ, hdist⟩ := (hTb m k).resolve_left hne
  have hle : 2 * Nat.pair m 0 + 1 + 1 ≤ 2 * Nat.pair m k + 1 + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact le_rfl
    · have := Nat.pair_lt_pair_right m hk0; omega
  have hpt'' := pt_mono hr hI hR hle hpt₀
  rw [hpt'] at hpt''
  simp only [Option.some.injEq, Prod.mk.injEq] at hpt''
  obtain ⟨rfl, rfl⟩ := hpt''
  have hZok := (hI _).ok Z hZ
  obtain ⟨t, htZ⟩ := hZne
  obtain ⟨ε', hε', hε'Z⟩ := hZok.2.2.2.mono_heights htZ
  have htH := hZok.2.2.2.1 htZ
  have htK : t ∈ K := hOmK ⟨htH, hZΩ htZ⟩
  have hxm : ((U.i : ℝ) + (U.j + 1)) / 2 ∈ Ioo (U.i : ℝ) (U.j + 1) :=
    ⟨by linarith, by linarith⟩
  have hp : (stage U.k).φ (((U.i : ℝ) + (U.j + 1)) / 2, t) ∈ X.carrier := by
    rw [hXK]; exact ⟨_, ⟨hxm, htK⟩, rfl⟩
  obtain ⟨Y, hY, hYpts⟩ := exists_strip_near hX hxm htH hp hε'
  refine ⟨Y, hY, eq_empty_iff_forall_notMem.2 fun w hw => ?_⟩
  obtain ⟨⟨hwY, hwT⟩, hwS⟩ := hw
  obtain ⟨x'', hx'', t'', ht''H, ht'', rfl⟩ := hYpts w hwY
  have ht''Z : t'' ∈ Z.C := hε'Z ⟨ht''H, by rw [abs_lt] at ht''; linarith [ht''.1],
    by rw [abs_lt] at ht''; linarith [ht''.2]⟩
  obtain ⟨x, y, he, h1, h2, hyH, hkey⟩ := mem_TT hr hI hR hwT
  have hxy := φ_inj_U U (Ioo_subset_Icc_self hx'') (heights_subset_Icc U ht''H)
    ⟨by linarith, by linarith⟩ (heights_subset_Icc U hyH) he
  obtain ⟨rfl, rfl⟩ := hxy
  have hd := hdist x'' (hkey _ Z hZ ht''Z) t'' ht''Z
  exact hball (show _ ∈ ball _ ρ by rw [mem_ball]; linarith) hwS

end final

/-- **Lemma 3.** -/
theorem lemma3_proof {A B : Set E} (hB : B ⊆ Q.I)
    (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    (hc : (A ∪ B).Countable) (hbad : (B \ Q.bad).Nonempty)
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty) :
    ∃ T, IsSeparator Q.I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator Q.I S → Disjoint S B →
        ∀ U ∈ Q.G S, ∃ V ∈ Q.G S, V.carrier ⊆ U.carrier ∧ V.carrier ∩ S ∩ T = ∅ := by
  obtain ⟨b, hbB, hbbad⟩ := hbad
  obtain ⟨W₀, hbW⟩ := exists_section_mem (hB hbB) hbbad
  obtain ⟨U, S0, -, hS0, hS0A, hUG, hlam0⟩ := h2 W₀ ⟨b, hbW, hbB⟩
  obtain ⟨r, hr, hrr, hG0⟩ := exists_root_box hS0.1 hUG
  obtain ⟨eA, heA⟩ : ∃ eA : ℕ → E, A ⊆ range eA :=
    Set.countable_iff_exists_subset_range.1 (hc.mono subset_union_left)
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℚ × ℚ, Function.Surjective e := exists_surjective_nat _
  set Ω : ℕ → ℝ × ℝ := fun m => (((e m).1 : ℝ), ((e m).2 : ℝ)) with hΩdef
  have hΩ : ∀ q₁ q₂ : ℚ, ∃ m, Ω m = ((q₁ : ℝ), (q₂ : ℝ)) := fun q₁ q₂ => by
    obtain ⟨m, hm⟩ := he (q₁, q₂)
    exact ⟨m, by simp only [hΩdef, hm]⟩
  set β₀ : Box := ⟨U.i + r, U.j + 1 - r, heights U⟩ with hβ₀def
  set st₀ : St := ⟨{β₀}, fun _ => none⟩ with hst₀def
  have hI₀ : Inv A B U r Ω st₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro β rfl
      exact ⟨show (U.i : ℝ) < U.i + r by linarith, hrr,
        show (U.j : ℝ) + 1 - r < U.j + 1 by linarith, relOpen_heights U⟩
    · rintro β rfl; exact ⟨S0, hS0, hS0A, hG0, hlam0⟩
    · rintro β rfl; exact le_rfl
    · rintro β rfl; exact le_rfl
    · rintro β rfl β' rfl h; exact absurd rfl h
    · intro y hy; exact ⟨β₀, rfl, hy⟩
    · refine Set.finite_empty.subset ?_
      rintro y ⟨m, x, h⟩; cases h
    · intro m x y h; cases h
    · intro m x y h; cases h
    · intro m m' x x' y h; cases h
  let Task : ℕ → St → Prop := fun n st => if n % 2 = 0 then ATask A U (eA (n / 2)) st
    else BTask U Ω (Nat.unpair (n / 2)).1 (Nat.unpair (n / 2)).2 st
  obtain ⟨f, -, hfI, hfR⟩ := exists_seq (P := Inv A B U r Ω)
    (R := fun n st st' => Rel st st' ∧ Task n st') st₀ hI₀ (fun n st hst => by
      by_cases hn : n % 2 = 0
      · obtain ⟨st', h1, h2', h3⟩ := stepA hcomp hst (eA (n / 2))
        exact ⟨st', h1, h2', by simp only [Task, if_pos hn]; exact h3⟩
      · obtain ⟨st', h1, h2', h3⟩ := stepB h2 hst (Nat.unpair (n / 2)).1 (Nat.unpair (n / 2)).2
        exact ⟨st', h1, h2', by simp only [Task, if_neg hn]; exact h3⟩)
  have hR : ∀ n, Rel (f n) (f (n + 1)) := fun n => (hfR n).1
  have hTa : ∀ i, ATask A U (eA i) (f (2 * i + 1)) := fun i => by
    have := (hfR (2 * i)).2
    simp only [Task] at this
    rwa [if_pos (by omega), show 2 * i / 2 = i by omega] at this
  have hTb : ∀ m k, BTask U Ω m k (f (2 * Nat.pair m k + 1 + 1)) := fun m k => by
    have := (hfR (2 * Nat.pair m k + 1)).2
    simp only [Task] at this
    rwa [if_neg (by omega), show (2 * Nat.pair m k + 1) / 2 = Nat.pair m k by omega,
      Nat.unpair_pair] at this
  refine ⟨TT U r f, TT_sep hr hfI hR, TT_disj_A hr hfI hR heA hTa, fun S hS hSB U' hU' => ?_⟩
  obtain ⟨V, hV, hVU, hVe⟩ := lemma2 (S := S) (TT_subset hr hfI hR)
    (fun X hX => TT_star hr hfI hR hΩ hTb hS hSB hX) U' hU'
  refine ⟨V, hV, hVU, ?_⟩
  rw [← hVe]; ext; simp only [mem_inter_iff]; tauto

end Plane

end

end Erdos910.Rudin
