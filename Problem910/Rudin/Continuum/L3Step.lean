import Rudin.Continuum.L3Root

/-!
# Lemma 3: the steps of the construction

Fix a section `U` (with property λ). In the coordinates of `U`, a *state* is a set of *leaves*,
boxes `(a, b) × C` whose sets of heights `C` partition `H`, together with finitely many chosen
points of `B` (`pt m`, chosen for the `m`-th interval of heights `Ω m`). The construction
refines the leaves step by step:

* an **A-step** for a point `p ∈ A`: the leaf over the height of `p` is split (`resolve`) so
  that the new leaf over that height lies to one side of `p`;
* a **B-step** for `(m, k)`: a point of `B` over `Ω m` is chosen once and for all, and a leaf
  of size `< 1 / (k + 1)` next to it is split off (`exists_pbox`).

Leaves never grow: each new leaf lies in an old one.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-- A state of the construction: leaves and chosen points. -/
structure St where
  L : Set Box
  pt : ℕ → Option (ℝ × ℝ)

/-- The heights of the chosen points. -/
def St.heights (st : St) : Set ℝ := {y | ∃ m x, st.pt m = some (x, y)}

section steps

variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)

/-- The `m`-th interval of heights. -/
def Om (m : ℕ) : Set ℝ := Ioo (Ω m).1 (Ω m).2

/-- The invariant of the construction. -/
structure Inv (st : St) : Prop where
  ok : ∀ β ∈ st.L, β.Ok U
  lam : ∀ β ∈ st.L, Lam A B U β
  lo : ∀ β ∈ st.L, (U.i : ℝ) + r ≤ β.a
  hi : ∀ β ∈ st.L, β.b ≤ U.j + 1 - r
  disj : ∀ β ∈ st.L, ∀ β' ∈ st.L, β ≠ β' → Disjoint β.C β'.C
  cover : ∀ y ∈ heights U, ∃ β ∈ st.L, y ∈ β.C
  fin : st.heights.Finite
  ptB : ∀ m x y, st.pt m = some (x, y) →
    (stage U.k).φ (x, y) ∈ B ∧ y ∈ heights U ∧ y ∈ Om Ω m
  ptin : ∀ m x y, st.pt m = some (x, y) → ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b
  uniq : ∀ m m' x x' y, st.pt m = some (x, y) → st.pt m' = some (x', y) → x = x'

/-- One state refines another. -/
def Rel (st st' : St) : Prop :=
  (∀ Z ∈ st'.L, ∃ β ∈ st.L, β.a ≤ Z.a ∧ Z.b ≤ β.b ∧ Z.C ⊆ β.C) ∧
    ∀ m q, st.pt m = some q → st'.pt m = some q

/-- The record of an A-step for `p`. -/
def ATask (p : E) (st : St) : Prop :=
  p ∈ A → ∀ x y, p = (stage U.k).φ (x, y) → x ∈ Ioo (U.i : ℝ) (U.j + 1) → y ∈ heights U →
    ∀ Z ∈ st.L, y ∈ Z.C → x ∉ Icc Z.a Z.b

/-- The record of a B-step for `(m, k)`. -/
def BTask (m k : ℕ) (st : St) : Prop :=
  heights U ∩ Om Ω m = ∅ ∨ ∃ x y, st.pt m = some (x, y) ∧ ∃ Z ∈ st.L, Z.C.Nonempty ∧
    Z.C ⊆ Om Ω m ∧ ∀ x' ∈ Icc Z.a Z.b, ∀ y' ∈ Z.C,
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < 1 / ((k : ℝ) + 1)

variable {A B U r Ω}

theorem rel_refl (st : St) : Rel st st :=
  ⟨fun Z hZ => ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩, fun _ _ h => h⟩

theorem rel_trans {st₁ st₂ st₃ : St} (h₁ : Rel st₁ st₂) (h₂ : Rel st₂ st₃) : Rel st₁ st₃ := by
  refine ⟨fun Z hZ => ?_, fun m q h => h₂.2 m q (h₁.2 m q h)⟩
  obtain ⟨β, hβ, h1, h2, h3⟩ := h₂.1 Z hZ
  obtain ⟨γ, hγ, h1', h2', h3'⟩ := h₁.1 β hβ
  exact ⟨γ, hγ, h1'.trans h1, h2.trans h2', h3.trans h3'⟩

/-- The leaf over a height is unique. -/
theorem Inv.leaf_eq {st : St} (hI : Inv A B U r Ω st) {β β' : Box} (hβ : β ∈ st.L)
    (hβ' : β' ∈ st.L) {y : ℝ} (hy : y ∈ β.C) (hy' : y ∈ β'.C) : β = β' := by
  by_contra h
  exact Set.disjoint_left.1 (hI.disj β hβ β' hβ' h) hy hy'

/-- Replacing a leaf by two leaves which split it. -/
theorem Inv.replace {st : St} (hI : Inv A B U r Ω st) {β β₁ β₂ : Box} (hβ : β ∈ st.L)
    (hC : β₁.C ∪ β₂.C = β.C) (hd : Disjoint β₁.C β₂.C) (hok₁ : β₁.Ok U) (hok₂ : β₂.Ok U)
    (hl₁ : Lam A B U β₁) (hl₂ : Lam A B U β₂)
    (ha₁ : β.a ≤ β₁.a) (hb₁ : β₁.b ≤ β.b) (ha₂ : β.a ≤ β₂.a) (hb₂ : β₂.b ≤ β.b)
    (hp₁ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₁.C → x ∈ Ioo β₁.a β₁.b)
    (hp₂ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₂.C → x ∈ Ioo β₂.a β₂.b) :
    Inv A B U r Ω ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ ∧
      Rel st ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ := by
  have hC₁ : β₁.C ⊆ β.C := hC ▸ subset_union_left
  have hC₂ : β₂.C ⊆ β.C := hC ▸ subset_union_right
  have hmem : ∀ Z ∈ (st.L \ {β}) ∪ {β₁, β₂}, (Z ∈ st.L ∧ Z ≠ β) ∨ Z = β₁ ∨ Z = β₂ := by
    rintro Z (⟨hZ, hZβ⟩ | hZ)
    · exact Or.inl ⟨hZ, hZβ⟩
    · exact Or.inr hZ
  -- old leaves other than `β` are disjoint from the new ones
  have hdold : ∀ Z ∈ st.L, Z ≠ β → Disjoint Z.C β.C := fun Z hZ hZβ => hI.disj Z hZ β hβ hZβ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hI.fin, hI.ptB, ?_, hI.uniq⟩, ?_, fun _ _ h => h⟩
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.ok Z hZ, hok₁, hok₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.lam Z hZ, hl₁, hl₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.lo Z hZ, (hI.lo β hβ).trans ha₁, (hI.lo β hβ).trans ha₂]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.hi Z hZ, hb₁.trans (hI.hi β hβ), hb₂.trans (hI.hi β hβ)]
  · intro Z hZ Z' hZ' hne
    rcases hmem Z hZ with ⟨h1, h1β⟩ | rfl | rfl <;>
      rcases hmem Z' hZ' with ⟨h2, h2β⟩ | rfl | rfl
    · exact hI.disj Z h1 Z' h2 hne
    · exact (hdold Z h1 h1β).mono_right hC₁
    · exact (hdold Z h1 h1β).mono_right hC₂
    · exact ((hdold Z' h2 h2β).mono_right hC₁).symm
    · exact absurd rfl hne
    · exact hd
    · exact ((hdold Z' h2 h2β).mono_right hC₂).symm
    · exact hd.symm
    · exact absurd rfl hne
  · intro y hy
    obtain ⟨Z, hZ, hyZ⟩ := hI.cover y hy
    by_cases hZβ : Z = β
    · subst hZβ
      rw [← hC] at hyZ
      rcases hyZ with h | h
      · exact ⟨β₁, Or.inr (Or.inl rfl), h⟩
      · exact ⟨β₂, Or.inr (Or.inr rfl), h⟩
    · exact ⟨Z, Or.inl ⟨hZ, hZβ⟩, hyZ⟩
  · intro m x y hpt Z hZ hyZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    exacts [hI.ptin m x y hpt Z hZ hyZ, hp₁ m x y hpt hyZ, hp₂ m x y hpt hyZ]
  · intro Z hZ
    rcases hmem Z hZ with ⟨hZ, -⟩ | rfl | rfl
    · exact ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩
    · exact ⟨β, hβ, ha₁, hb₁, hC₁⟩
    · exact ⟨β, hβ, ha₂, hb₂, hC₂⟩

/-- Choosing a new point for `Ω m`. -/
theorem Inv.addPoint {st : St} (hI : Inv A B U r Ω st) {m : ℕ} (hm : st.pt m = none)
    {x y : ℝ} (hB : (stage U.k).φ (x, y) ∈ B) (hy : y ∈ heights U) (hyΩ : y ∈ Om Ω m)
    (hin : ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b)
    (hu : ∀ m' x', st.pt m' = some (x', y) → x' = x) :
    Inv A B U r Ω ⟨st.L, Function.update st.pt m (some (x, y))⟩ ∧
      Rel st ⟨st.L, Function.update st.pt m (some (x, y))⟩ := by
  have hupd : ∀ m' q, Function.update st.pt m (some (x, y)) m' = some q →
      (m' = m ∧ q = (x, y)) ∨ (m' ≠ m ∧ st.pt m' = some q) := by
    intro m' q h
    by_cases hm' : m' = m
    · subst hm'; rw [Function.update_self] at h; exact Or.inl ⟨rfl, (Option.some_inj.1 h).symm⟩
    · rw [Function.update_of_ne hm'] at h; exact Or.inr ⟨hm', h⟩
  refine ⟨⟨hI.ok, hI.lam, hI.lo, hI.hi, hI.disj, hI.cover, ?_, ?_, ?_, ?_⟩,
    fun Z hZ => ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩, fun m' q h => ?_⟩
  · refine (hI.fin.insert y).subset ?_
    rintro y' ⟨m', x', h⟩
    rcases hupd m' _ h with ⟨-, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; exact Or.inl h'.2
    · exact Or.inr ⟨m', x', h'⟩
  · intro m' x' y' h
    rcases hupd m' _ h with ⟨rfl, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact ⟨hB, hy, hyΩ⟩
    · exact hI.ptB m' x' y' h'
  · intro m' x' y' h
    rcases hupd m' _ h with ⟨-, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hin
    · exact hI.ptin m' x' y' h'
  · intro m₁ m₂ x₁ x₂ y' h₁ h₂
    rcases hupd m₁ _ h₁ with ⟨-, h₁'⟩ | ⟨-, h₁'⟩ <;> rcases hupd m₂ _ h₂ with ⟨-, h₂'⟩ | ⟨-, h₂'⟩
    · simp only [Prod.mk.injEq] at h₁' h₂'; rw [h₁'.1, h₂'.1]
    · simp only [Prod.mk.injEq] at h₁'; obtain ⟨rfl, rfl⟩ := h₁'; exact (hu m₂ x₂ h₂').symm
    · simp only [Prod.mk.injEq] at h₂'; obtain ⟨rfl, rfl⟩ := h₂'; exact hu m₁ x₁ h₁'
    · exact hI.uniq m₁ m₂ x₁ x₂ y' h₁' h₂'
  · have hm' : m' ≠ m := by rintro rfl; rw [hm] at h; exact absurd h (by simp)
    show Function.update st.pt m (some (x, y)) m' = some q
    rw [Function.update_of_ne hm']; exact h

/-- **The A-step.** -/
theorem stepA (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    {st : St} (hI : Inv A B U r Ω st) (p : E) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ ATask A U p st' := by
  by_cases hpA : p ∈ A
  swap
  · exact ⟨st, hI, rel_refl st, fun h => absurd h hpA⟩
  by_cases hex : ∃ x y, p = (stage U.k).φ (x, y) ∧ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∧ y ∈ heights U
  swap
  · exact ⟨st, hI, rel_refl st, fun _ x y hp hx hy => absurd ⟨x, y, hp, hx, hy⟩ hex⟩
  obtain ⟨x, y, rfl, hx, hy⟩ := hex
  have hcoord : ∀ x' y', (stage U.k).φ (x, y) = (stage U.k).φ (x', y') →
      x' ∈ Ioo (U.i : ℝ) (U.j + 1) → y' ∈ heights U → x' = x ∧ y' = y := fun x' y' he hx' hy' => by
    have := φ_inj_U U (Ioo_subset_Icc_self hx) (heights_subset_Icc U hy)
      (Ioo_subset_Icc_self hx') (heights_subset_Icc U hy') he
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨β, hβ, hyβ⟩ := hI.cover y hy
  by_cases hxβ : x ∈ Icc β.a β.b
  swap
  · refine ⟨st, hI, rel_refl st, fun _ x' y' he hx' hy' Z hZ hyZ => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcoord x' y' he hx' hy'
    rw [hI.leaf_eq hZ hβ hyZ hyβ]; exact hxβ
  obtain ⟨S, hS, hSA, hG, hlam⟩ := hI.lam β hβ
  have hok := hI.ok β hβ
  have hyF : y ∉ st.heights := by
    rintro ⟨m, xq, hq⟩
    have hqB := (hI.ptB m xq y hq).1
    have hxq := hI.ptin m xq y hq β hβ hyβ
    exact hcomp ((stage U.k).φ (x, y))
      ⟨⟨_, mem_composant_of_height U (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx) hy, hpA⟩,
        ⟨_, mem_composant_of_height U (Ioo_subset_Icc_self hx)
          (hok.a_mem (Ioo_subset_Icc_self hxq)) hy, hqB⟩⟩
  obtain ⟨β', hok', hG', hC'c, hyC', hC'β, hC'F, ha', hb', hx'⟩ :=
    resolve hS.1 hok hG hxβ hyβ (fun h => Set.disjoint_left.1 hSA h hpA) hI.fin hyF
  set β₂ : Box := ⟨β.a, β.b, β.C \ β'.C⟩ with hβ₂def
  have hok₂ : β₂.Ok U := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.diff_closed hC'c⟩
  obtain ⟨hI', hR⟩ := hI.replace hβ (β₁ := β') (β₂ := β₂) (union_diff_cancel hC'β)
    disjoint_sdiff_right hok' hok₂ ⟨S, hS, hSA, hG', hlam⟩
    ⟨S, hS, hSA, GB.mono hS.1 hok hG hok₂.2.2.2 sdiff_subset, hlam⟩ ha' hb' le_rfl le_rfl
    (fun m xq yq hq hyq => absurd ⟨m, xq, hq⟩ (Set.disjoint_left.1 hC'F hyq))
    (fun m xq yq hq hyq => hI.ptin m xq yq hq β hβ hyq.1)
  refine ⟨_, hI', hR, fun _ x' y' he hx'' hy' Z hZ hyZ => ?_⟩
  obtain ⟨rfl, rfl⟩ := hcoord x' y' he hx'' hy'
  rcases hZ with ⟨hZ, hZβ⟩ | rfl | rfl
  · exact absurd (hI.leaf_eq hZ hβ hyZ hyβ) hZβ
  · exact hx'
  · exact absurd hyC' hyZ.2

/-- **The B-step.** -/
theorem stepB (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {st : St} (hI : Inv A B U r Ω st) (m k : ℕ) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ BTask U Ω m k st' := by
  by_cases hΩ : heights U ∩ Om Ω m = ∅
  · exact ⟨st, hI, rel_refl _, Or.inl hΩ⟩
  -- a chosen point for `Ω m`
  obtain ⟨st₁, hI₁, hR₁, x, y, hpt⟩ : ∃ st₁, Inv A B U r Ω st₁ ∧ Rel st st₁ ∧
      ∃ x y, st₁.pt m = some (x, y) := by
    cases hpm : st.pt m with
    | some q => exact ⟨st, hI, rel_refl _, q.1, q.2, hpm⟩
    | none =>
      obtain ⟨y₀, hy₀H, hy₀Ω⟩ := nonempty_iff_ne_empty.2 hΩ
      obtain ⟨β, hβ, hy₀β⟩ := hI.cover y₀ hy₀H
      have hok := hI.ok β hβ
      by_cases hold : ∃ y' ∈ β.C ∩ Om Ω m, y' ∈ st.heights
      · obtain ⟨y', hy'O, m', x', hm'⟩ := hold
        obtain ⟨hB', hy'H, -⟩ := hI.ptB m' x' y' hm'
        obtain ⟨hI', hR'⟩ := hI.addPoint hpm hB' hy'H hy'O.2 (hI.ptin m' x' y' hm')
          (fun m'' x'' h => hI.uniq m'' m' x'' x' y' h hm')
        exact ⟨_, hI', hR', x', y', Function.update_self ..⟩
      · obtain ⟨S, hS, hSA, hG, hlam⟩ := hI.lam β hβ
        obtain ⟨xp, yp, hxp, hypO, hpB⟩ := exists_B_point hS.1 hok hG hlam
          (hok.2.2.2.inter_Ioo _ _) inter_subset_left ⟨hy₀β, hy₀Ω⟩
        have hypH := hok.2.2.2.1 hypO.1
        obtain ⟨hI', hR'⟩ := hI.addPoint hpm hpB hypH hypO.2
          (fun γ hγ hyγ => by rw [hI.leaf_eq hγ hβ hyγ hypO.1]; exact hxp)
          (fun m'' x'' h => absurd ⟨yp, hypO, m'', x'', h⟩ hold)
        exact ⟨_, hI', hR', xp, yp, Function.update_self ..⟩
  -- the leaf of the chosen point
  obtain ⟨hqB, hyH, hyΩ⟩ := hI₁.ptB m x y hpt
  obtain ⟨β, hβ, hyβ⟩ := hI₁.cover y hyH
  have hxβ := hI₁.ptin m x y hpt β hβ hyβ
  have hok := hI₁.ok β hβ
  have hxU : x ∈ Ioo (U.i : ℝ) (U.j + 1) := hok.a_mem' (Ioo_subset_Icc_self hxβ)
  obtain ⟨ε₁, hε₁, hβsub⟩ := hok.2.2.2.mono_heights hyβ
  obtain ⟨ε₂, hε₂, hfar⟩ := exists_far_finite (hI₁.fin.diff (s := st₁.heights) (t := {y}))
    (fun h => h.2 rfl)
  obtain ⟨ε₃, hε₃, hcont⟩ := cont_U U (Ioo_subset_Icc_self hxU) (heights_subset_Icc U hyH)
    (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
  set δ := min (min ε₁ ε₂) (min ε₃ (min (min (x - β.a) (β.b - x))
    (min (y - (Ω m).1) ((Ω m).2 - y)))) with hδdef
  have hδ : 0 < δ := by
    have h1 : 0 < x - β.a := by linarith [hxβ.1]
    have h2 : 0 < β.b - x := by linarith [hxβ.2]
    have h3 : 0 < y - (Ω m).1 := by linarith [hyΩ.1]
    have h4 : 0 < (Ω m).2 - y := by linarith [hyΩ.2]
    exact lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min (lt_min h1 h2) (lt_min h3 h4)))
  have hδ1 : δ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ x - β.a := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ5 : δ ≤ β.b - x := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ6 : δ ≤ y - (Ω m).1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ7 : δ ≤ (Ω m).2 - y := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Z, hZok, hZlam, hZc, hZne, hZC, hZa, hZb⟩ := exists_pbox h2 hxU hyH hqB hδ
  have hZH : Z.C ⊆ heights U := hZok.2.2.2.1
  have hZβ : Z.C ⊆ β.C := fun t ht => hβsub ⟨hZH ht, by linarith [(hZC ht).1],
    by linarith [(hZC ht).2]⟩
  set β₂ : Box := ⟨β.a, β.b, β.C \ Z.C⟩ with hβ₂def
  have hok₂ : β₂.Ok U := ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.diff_closed hZc⟩
  obtain ⟨S, hS, hSA, hG, hlam⟩ := hI₁.lam β hβ
  obtain ⟨hI₂, hR₂⟩ := hI₁.replace hβ (β₁ := Z) (β₂ := β₂) (union_diff_cancel hZβ)
    disjoint_sdiff_right hZok hok₂ hZlam
    ⟨S, hS, hSA, GB.mono hS.1 hok hG hok₂.2.2.2 sdiff_subset, hlam⟩
    (by linarith [hZa.1]) (by linarith [hZb.2]) le_rfl le_rfl
    (fun m' x' y' hq hy' => by
      by_cases hyy : y' = y
      · subst hyy
        rw [hI₁.uniq m' m x' x y' hq hpt]; exact ⟨hZa.2, hZb.1⟩
      · exact absurd ⟨⟨m', x', hq⟩, hyy⟩ (hfar y' (by
          rw [abs_lt]; constructor <;> linarith [(hZC hy').1, (hZC hy').2])))
    (fun m' x' y' hq hy' => hI₁.ptin m' x' y' hq β hβ hy'.1)
  refine ⟨_, hI₂, rel_trans hR₁ hR₂, Or.inr ⟨x, y, hpt, Z, Or.inr (Or.inl rfl), hZne,
    fun t ht => ⟨by linarith [(hZC ht).1], by linarith [(hZC ht).2]⟩,
    fun x' hx' y' hy' => ?_⟩⟩
  refine hcont x' y' (hZok.a_mem hx') (heights_subset_Icc U (hZH hy')) ?_ ?_
  · rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2, hZa.1, hZb.2]
  · rw [abs_lt]; constructor <;> linarith [(hZC hy').1, (hZC hy').2]

end steps

end Plane

end

end Erdos910.Rudin
