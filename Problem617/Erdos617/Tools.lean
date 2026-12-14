import Erdos617.Basic

/-!
# Erdős Problem 617, r = 6: general tools

Averaging, the split of a vertex set around one vertex, clique peeling, cover arguments and the
terminal lemma of Sneiderman's proof, all stated for doubled edge counts `P`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Averaging -/

/-- Deleting a vertex of maximum degree. -/
lemma exists_erase_le {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, P G (W.erase v) * W.card + 2 * P G W ≤ P G W * W.card := by
  obtain ⟨v, hv, hmax⟩ := W.exists_max_image (fun x => dg G x W) hW
  refine ⟨v, hv, ?_⟩
  have hsplit : P G W = P G (W.erase v) + 2 * dg G v (W.erase v) := by
    rw [← P_insert (Finset.notMem_erase v W), Finset.insert_erase hv]
  rw [dg_erase_self] at hsplit
  have hsum : P G W ≤ W.card * dg G v W := by
    rw [P_eq_sum]
    calc ∑ x ∈ W, dg G x W ≤ ∑ _x ∈ W, dg G v W := Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = W.card * dg G v W := by rw [Finset.sum_const, smul_eq_mul]
  nlinarith

/-- Some `q`-subset of `W` carries at most the average share of the edges. -/
lemma exists_subset_avg (W : Finset V) (q : ℕ) (hq : q ≤ W.card) :
    ∃ S ⊆ W, S.card = q ∧
      P G S * (W.card * (W.card - 1)) ≤ P G W * (q * (q - 1)) := by
  induction h : W.card - q generalizing q with
  | zero =>
    have : q = W.card := by omega
    subst this
    exact ⟨W, subset_rfl, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨S', hS'W, hS'c, hS'⟩ := ih (q + 1) (by omega) (by omega)
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hle⟩ := exists_erase_le (G := G) hne
    refine ⟨S'.erase v, (Finset.erase_subset _ _).trans hS'W, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hv, hS'c]; rfl
    · rw [hS'c] at hle
      have hq1 : q + 1 - 1 = q := by omega
      rw [hq1] at hS'
      -- P(S) (q+1) + 2 P(S') ≤ P(S') (q+1), and P(S') n(n-1) ≤ P(W) (q+1) q
      set n := W.card * (W.card - 1)
      set a := P G (S'.erase v)
      set b := P G S'
      set c := P G W
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · subst hq0
        have h0 : a + 2 * b ≤ b := by simpa using hle
        have ha : a = 0 := by omega
        simp [ha]
      · have h1 : a * (q + 1) * n + 2 * b * n ≤ b * n * (q + 1) := by nlinarith
        have h2 : b * n * (q + 1) ≤ c * ((q + 1) * q) * (q + 1) := by nlinarith
        have h3 : a * n * (q + 1) ≤ c * (q * (q - 1)) * (q + 1) := by
          have : b * n * (q + 1) = b * n * (q - 1) + 2 * b * n := by
            rcases q with _ | q
            · omega
            · simp; ring
          have h4 : b * n * (q - 1) ≤ c * ((q + 1) * q) * (q - 1) := by
            have := Nat.mul_le_mul_right (q - 1) hS'
            linarith
          have : c * ((q + 1) * q) * (q - 1) = c * (q * (q - 1)) * (q + 1) := by ring
          nlinarith
        exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-! ### Splitting a vertex set around one vertex -/

/-- Neighbours of `v` in `W`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (G.Adj v)

/-- Non-neighbours of `v` in `W`, other than `v`. -/
def nn (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (W : Finset V) : Finset V :=
  (W.erase v).filter (fun w => ¬ G.Adj v w)

lemma nb_subset (v : V) (W : Finset V) : nb G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma nn_subset (v : V) (W : Finset V) : nn G v W ⊆ W :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

lemma mem_nb {v x : V} {W : Finset V} : x ∈ nb G v W ↔ x ∈ W ∧ G.Adj v x := by
  unfold nb; rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨fun e => by subst e; exact G.irrefl h', h⟩, h'⟩

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

lemma v_not_mem_nb (v : V) (W : Finset V) : v ∉ nb G v W := by
  rw [mem_nb]; exact fun h => G.irrefl h.2

lemma v_not_mem_nn (v : V) (W : Finset V) : v ∉ nn G v W := by
  rw [mem_nn]; exact fun h => h.2.1 rfl

lemma disjoint_nb_nn (v : V) (W : Finset V) : Disjoint (nb G v W) (nn G v W) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_nb] at h1; rw [mem_nn] at h2; exact h2.2.2 h1.2

lemma card_nb (v : V) (W : Finset V) : (nb G v W).card = dg G v W := by
  rw [← dg_erase_self, dg_eq_card]; rfl

lemma split_eq {v : V} {W : Finset V} (hv : v ∈ W) :
    W = insert v (nb G v W ∪ nn G v W) := by
  ext x
  rw [Finset.mem_insert, Finset.mem_union, mem_nb, mem_nn]
  constructor
  · intro hx
    by_cases h : x = v
    · left; exact h
    · right; by_cases ha : G.Adj v x
      · left; exact ⟨hx, ha⟩
      · right; exact ⟨hx, h, ha⟩
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩) <;> assumption

lemma card_split {v : V} {W : Finset V} (hv : v ∈ W) :
    W.card = 1 + dg G v W + (nn G v W).card := by
  conv_lhs => rw [split_eq (G := G) hv]
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (disjoint_nb_nn v W), card_nb]
  · ring
  · rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩

lemma P_split {v : V} {W : Finset V} (hv : v ∈ W) :
    P G W = P G (nb G v W) + P G (nn G v W) + 2 * cr G (nb G v W) (nn G v W)
      + 2 * dg G v W := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  rw [P_insert hvn, P_union (disjoint_nb_nn v W), dg_union (disjoint_nb_nn v W)]
  have h1 : dg G v (nb G v W) = dg G v W := by
    rw [dg_eq_card, Finset.filter_true_of_mem (fun x hx => (mem_nb.mp hx).2), card_nb]
  have h2 : dg G v (nn G v W) = 0 := dg_eq_zero_of (fun x hx => (mem_nn.mp hx).2.2)
  rw [h1, h2]; ring

lemma dg_split {v x : V} {W : Finset V} (hv : v ∈ W) (hx : x ∈ nb G v W) :
    dg G x W = 1 + dg G x (nb G v W) + dg G x (nn G v W) := by
  conv_lhs => rw [split_eq (G := G) hv]
  have hvn : v ∉ nb G v W ∪ nn G v W := by
    rw [Finset.mem_union, not_or]; exact ⟨v_not_mem_nb v W, v_not_mem_nn v W⟩
  unfold dg
  rw [Finset.sum_insert hvn, Finset.sum_union (disjoint_nb_nn v W)]
  have : G.Adj x v := (mem_nb.mp hx).2.symm
  simp [this]; ring

/-- Summing the minimum degree over the neighbourhood. -/
lemma mindeg_sum {v : V} {W : Finset V} {d : ℕ} (hv : v ∈ W) (hmin : ∀ x ∈ W, d ≤ dg G x W) :
    dg G v W * d ≤ dg G v W + P G (nb G v W) + cr G (nb G v W) (nn G v W) := by
  have : ∑ x ∈ nb G v W, d ≤ ∑ x ∈ nb G v W,
      (1 + dg G x (nb G v W) + dg G x (nn G v W)) := by
    refine Finset.sum_le_sum (fun x hx => ?_)
    rw [← dg_split hv hx]; exact hmin x (nb_subset v W hx)
  rw [Finset.sum_const, smul_eq_mul, card_nb, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, card_nb] at this
  unfold P cr; simpa using this

lemma alpha_nn {v : V} {W : Finset V} {s : ℕ} (hv : v ∈ W) (h : AlphaLe G W (s + 1)) :
    AlphaLe G (nn G v W) s := by
  intro S hS hI
  have hvS : v ∉ S := fun hvS => v_not_mem_nn v W (hS hvS)
  have := h (insert v S) (Finset.insert_subset hv (hS.trans (nn_subset v W)))
    (indep_insert hI (fun x hx => (mem_nn.mp (hS hx)).2.2))
  rw [Finset.card_insert_of_notMem hvS] at this; omega

/-- Existence of a minimum-degree vertex. -/
lemma exists_mindeg {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ W, dg G v W ≤ dg G x W :=
  W.exists_min_image (fun x => dg G x W) hW

/-- The doubled edge count bounds the minimum degree. -/
lemma mindeg_le {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    W.card * dg G v W ≤ P G W := by
  rw [P_eq_sum]
  calc W.card * dg G v W = ∑ _x ∈ W, dg G v W := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ W, dg G x W := Finset.sum_le_sum hmin

/-- The two accounting inequalities, in doubled form: `P(N) ≤ d(d-1)` and
`P(N) + cr(N,U) ≥ d(d-1)`. Consequently `P W ≥ P U + 2d + d(d-1)`. -/
lemma accounting {v : V} {W : Finset V} (hv : v ∈ W) (hmin : ∀ x ∈ W, dg G v W ≤ dg G x W) :
    P G (nn G v W) + 2 * dg G v W + dg G v W * (dg G v W - 1) ≤ P G W := by
  have h1 := mindeg_sum (G := G) hv hmin
  have h2 := P_le (G := G) (nb G v W)
  rw [card_nb] at h2
  rw [P_split (G := G) hv]
  set d := dg G v W
  have : d * d = d + d * (d - 1) := by
    rcases d with _ | d
    · simp
    · simp; ring
  omega

/-! ### Independence number two: non-neighbourhoods are cliques -/

lemma nn_clq {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2) : Clq G (nn G x U) := by
  intro y hy z hz hyz
  by_contra hadj
  have hy' := mem_nn.mp hy
  have hz' := mem_nn.mp hz
  have hI : Indep G {x, y, z} := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact hy'.2.2
      | exact hz'.2.2
      | exact fun h => hy'.2.2 h.symm
      | exact fun h => hz'.2.2 h.symm
      | exact hadj
      | exact fun h => hadj h.symm
  have hsub : ({x, y, z} : Finset V) ⊆ U := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy'.1
    · exact hz'.1
  have := hα _ hsub hI
  have hxy : x ≠ y := fun h => hy'.2.1 h.symm
  have hxz : x ≠ z := fun h => hz'.2.1 h.symm
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
  omega

lemma card_nn_le_five {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : (nn G x U).card ≤ 5 := by
  by_contra h
  exact hK (hasK6_of_clq (nn_subset x U) (by omega) (nn_clq hx hα))

lemma dg_ge_of_alpha2 {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2)
    (hK : ¬ HasK6 G U) : U.card ≤ dg G x U + 6 := by
  have := card_split (G := G) hx
  have := card_nn_le_five hx hα hK
  omega

lemma P_ge_of_alpha2 {U : Finset V} (hα : AlphaLe G U 2) (hK : ¬ HasK6 G U) :
    U.card * (U.card - 6) ≤ P G U := by
  rw [P_eq_sum]
  calc U.card * (U.card - 6) = ∑ _x ∈ U, (U.card - 6) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ U, dg G x U := Finset.sum_le_sum (fun x hx => by
        have := dg_ge_of_alpha2 hx hα hK; omega)

/-! ### Clique peeling -/

lemma peel_alpha {W B : Finset V} {s : ℕ} (hA : Adm G W) (hα : AlphaLe G W (s + 1)) (hs : s ≤ 4)
    (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) : AlphaLe G (W \ B) s := by
  intro I hI hInd
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have hIc : I.card ≤ s + 1 := hα I hIW hInd
  -- the vertices of B adjacent to some vertex of I
  set T := I.biUnion (fun x => B.filter (G.Adj x)) with hT
  have hTc : T.card ≤ I.card := by
    calc T.card ≤ ∑ x ∈ I, (B.filter (G.Adj x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ I, 1 := Finset.sum_le_sum (fun x hx => by
          rw [← dg_eq_card]
          exact hA.dg_clq6_le_one hBW hB hq (hIW hx) (Finset.mem_sdiff.mp (hI hx)).2)
      _ = I.card := by simp
  have hTB : T ⊆ B := Finset.biUnion_subset.mpr (fun x _ => Finset.filter_subset _ _)
  obtain ⟨b, hbB, hbT⟩ : ∃ b ∈ B, b ∉ T := by
    by_contra hcon
    push Not at hcon
    have : B ⊆ T := hcon
    have := Finset.card_le_card this
    omega
  have hbI : b ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hbB
  have hInd' : Indep G (insert b I) := by
    refine indep_insert hInd (fun x hx hadj => hbT ?_)
    rw [hT, Finset.mem_biUnion]
    exact ⟨x, hx, Finset.mem_filter.mpr ⟨hbB, hadj.symm⟩⟩
  have := hα _ (Finset.insert_subset (hBW hbB) hIW) hInd'
  rw [Finset.card_insert_of_notMem hbI] at this
  omega

lemma peel_P {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) (hq : Clq G B) :
    P G (W \ B) + 30 ≤ P G W := by
  have := P_union (G := G) (Finset.disjoint_sdiff : Disjoint B (W \ B))
  rw [Finset.union_sdiff_of_subset hBW, P_of_clq hq, hB] at this
  omega

lemma peel_card {W B : Finset V} (hBW : B ⊆ W) (hB : B.card = 6) :
    (W \ B).card + 6 = W.card := by
  have := Finset.card_sdiff_add_card_eq_card hBW
  omega

/-! ### Seven-set caps -/

/-- If `v` has six neighbours in an admissible set, they span at most ten edges. -/
lemma local_cap {v : V} {W : Finset V} (hA : Adm G W) (hv : v ∈ W) (hd : dg G v W = 6) :
    P G (nb G v W) ≤ 20 := by
  have hvn := v_not_mem_nb (G := G) v W
  have h7 : (insert v (nb G v W)).card = 7 := by
    rw [Finset.card_insert_of_notMem hvn, card_nb, hd]
  have := hA _ (Finset.insert_subset hv (nb_subset v W)) h7
  rw [P_insert hvn] at this
  have : dg G v (nb G v W) = 6 := by
    rw [dg_eq_card, Finset.filter_true_of_mem (fun x hx => (mem_nb.mp hx).2), card_nb, hd]
  omega

/-! ### Cover arguments -/

/-- Two non-adjacent vertices outside `U`, in a set with independence number three and no `K6`:
their neighbourhoods miss at most five vertices of `U`, and at most four if a third vertex is
non-adjacent to both. -/
lemma cover_two {W U : Finset V} {a a' : V} (hUW : U ⊆ W) (ha : a ∈ W) (ha' : a' ∈ W)
    (haU : a ∉ U) (ha'U : a' ∉ U) (hne : a ≠ a') (hnadj : ¬ G.Adj a a')
    (hα : AlphaLe G W 3) (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G a' U + 5 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj a' u) := ⟨_, rfl⟩
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, a', y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact hnadj
        | exact fun h => hnadj h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, a', y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact ha'
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have ha'y : a' ≠ y := fun h => ha'U (h ▸ hy.1)
    have ha'z : a' ≠ z := fun h => ha'U (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hne, hay, haz]),
      Finset.card_insert_of_notMem (by simp [ha'y, ha'z]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hT5 : T.card ≤ 5 := by
    by_contra h
    exact hK (hasK6_of_clq ((hT ▸ Finset.filter_subset _ _).trans hUW) (by omega) hTq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj a') ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj a' u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj a')) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj a'))
  rw [dg_eq_card, dg_eq_card]
  omega

/-- Three pairwise non-adjacent vertices outside `U` dominate `U` when the independence number
is at most three. -/
lemma cover_three {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3) :
    U.card ≤ dg G a U + dg G b U + dg G c U := by
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj b) ∪ U.filter (G.Adj c) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have n1 := h1 hu; have n2 := h2 hu; have n3 := h3 hu
    have hI : Indep G {a, b, c, u} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc | exact n1 | exact n2 | exact n3
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
        | exact fun h => n1 h.symm | exact fun h => n2 h.symm | exact fun h => n3 h.symm
    have hsub : ({a, b, c, u} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hUW hu
    have := hα _ hsub hI
    have hau : a ≠ u := fun h => haU (h ▸ hu)
    have hbu : b ≠ u := fun h => hbU (h ▸ hu)
    have hcu : c ≠ u := fun h => hcU (h ▸ hu)
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hau]),
      Finset.card_insert_of_notMem (by simp [hbc, hbu]),
      Finset.card_insert_of_notMem (by simp [hcu]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj b)) (U.filter (G.Adj c))
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj b))
  rw [dg_eq_card, dg_eq_card, dg_eq_card]
  omega

/-- The strengthened two-vertex cover: if `b` is non-adjacent to both `a` and `c`, the
neighbourhoods of `a` and `c` miss at most four vertices of `U`. -/
lemma cover_two_strong {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G c U + 4 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj c u) := ⟨_, rfl⟩
  have hTb : ∀ u ∈ T, G.Adj b u := by
    intro u hu
    rw [hT, Finset.mem_filter] at hu
    by_contra hbu
    have hu3 := cover_three (U := {u}) (W := W) (Finset.singleton_subset_iff.mpr (hUW hu.1))
      ha hb hc (by simp; exact fun h => haU (h ▸ hu.1)) (by simp; exact fun h => hbU (h ▸ hu.1))
      (by simp; exact fun h => hcU (h ▸ hu.1)) hab hac hbc nab nac nbc hα
    rw [dg_singleton, dg_singleton, dg_singleton] at hu3
    simp [hu.2.1, hu.2.2, hbu] at hu3
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, c, y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nac
        | exact fun h => nac h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, c, y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hc
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have hcy : c ≠ y := fun h => hcU (h ▸ hy.1)
    have hcz : c ≠ z := fun h => hcU (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hac, hay, haz]),
      Finset.card_insert_of_notMem (by simp [hcy, hcz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hbT : b ∉ T := fun h => hbU (Finset.mem_filter.mp (hT ▸ h)).1
  have hT4 : T.card ≤ 4 := by
    by_contra h
    have hq : Clq G (insert b T) := clq_insert hTq (fun x hx _ => hTb x hx)
    have hsub : insert b T ⊆ W := Finset.insert_subset hb ((hT ▸ Finset.filter_subset _ _).trans hUW)
    exact hK (hasK6_of_clq hsub (by rw [Finset.card_insert_of_notMem hbT]; omega) hq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj c) ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj c u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj c)) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj c))
  rw [dg_eq_card, dg_eq_card]
  omega

end Erdos617
