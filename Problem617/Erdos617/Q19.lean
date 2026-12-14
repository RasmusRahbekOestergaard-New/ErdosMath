import Erdos617.Small

/-!
# Erdős Problem 617, r = 6: the 19-vertex clique lemma

`Q19` (Sneiderman, Proposition 4.1): an admissible set of 19 vertices with independence number at
most three and at most 66 edges contains a `K6`.

The degree-six case is organised differently from the paper. If three neighbours of `v` are
pairwise non-adjacent we follow the paper's triangle argument (with a strengthened cover bound).
Otherwise we use two disjoint non-adjacent pairs, which replaces the paper's analysis of
triangle-free graphs on six vertices.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_pos_of_adj {v y : V} {S : Finset V} (hy : y ∈ S) (h : G.Adj v y) : 1 ≤ dg G v S := by
  rw [dg_eq_card]; exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩⟩

lemma sum_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : V → ℕ) :
    ∑ x ∈ ({a, b, c} : Finset V), f x = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]; ring

lemma sum_two {a b : V} (hab : a ≠ b) (f : V → ℕ) :
    ∑ x ∈ ({a, b} : Finset V), f x = f a + f b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

lemma card_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma not_adj_of_dg_zero {v y : V} {S : Finset V} (h : dg G v S = 0) (hy : y ∈ S) :
    ¬ G.Adj v y := fun hadj => by have := dg_pos_of_adj hy hadj; omega

/-- The degree-six case of the 19-vertex lemma. -/
lemma q19_six {W : Finset V} {v : V} (hv : v ∈ W) (hd : dg G v W = 6)
    (hUc : (nn G v W).card = 12) (hmin : ∀ x ∈ W, 6 ≤ dg G x W) (hα : AlphaLe G W 3)
    (hK : ¬ HasK6 G W) (hcap : P G (nb G v W) ≤ 20)
    (hbud : P G (nb G v W) + 2 * cr G (nb G v W) (nn G v W) ≤ 48) : False := by
  -- facts about `N = nb v W` and `U = nn v W`
  have hNc : (nb G v W).card = 6 := by rw [card_nb, hd]
  have hNW : nb G v W ⊆ W := nb_subset v W
  have hUW : nn G v W ⊆ W := nn_subset v W
  have hdisj : Disjoint (nb G v W) (nn G v W) := disjoint_nb_nn v W
  have hx : ∀ a ∈ nb G v W, 5 ≤ dg G a (nn G v W) + dg G a (nb G v W) := by
    intro a ha
    have := dg_split (G := G) hv ha
    have := hmin a (hNW ha)
    omega
  have cov2 : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, a ≠ b → ¬ G.Adj a b →
      7 ≤ dg G a (nn G v W) + dg G b (nn G v W) := by
    intro a ha b hb hab nab
    have := cover_two hUW (hNW ha) (hNW hb) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) hab nab hα hK
    omega
  have cov2s : ∀ a ∈ nb G v W, ∀ b ∈ nb G v W, ∀ c ∈ nb G v W, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c →
      8 ≤ dg G a (nn G v W) + dg G c (nn G v W) := by
    intro a ha b hb c hc hab hac hbc nab nac nbc
    have := cover_two_strong hUW (hNW ha) (hNW hb) (hNW hc) (Finset.disjoint_left.mp hdisj ha)
      (Finset.disjoint_left.mp hdisj hb) (Finset.disjoint_left.mp hdisj hc) hab hac hbc
      nab nac nbc hα hK
    omega
  have k6 : ∀ S ⊆ nb G v W, 5 ≤ S.card → Clq G S → False :=
    fun S hS hc hq => hK (k6_of_nb hv hS hc hq)
  have α4 : ∀ S ⊆ nb G v W, Indep G S → S.card ≤ 3 :=
    fun S hS hI => hα S (hS.trans hNW) hI
  have hXsum : cr G (nb G v W) (nn G v W) = ∑ a ∈ nb G v W, dg G a (nn G v W) := rfl
  -- generalise
  generalize nb G v W = N at *
  generalize nn G v W = U at *
  -- Case A: three pairwise non-adjacent neighbours
  by_cases hA : ∃ a ∈ N, ∃ b ∈ N, ∃ c ∈ N, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, nab, nac, nbc⟩ := hA
    have hTN : ({a, b, c} : Finset V) ⊆ N := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hTc := card_three hab hac hbc
    have hTind : Indep G ({a, b, c} : Finset V) := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
    obtain ⟨T, hT⟩ : ∃ T : Finset V, T = {a, b, c} := ⟨_, rfl⟩
    rw [← hT] at hTN hTc hTind
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ T := ⟨_, rfl⟩
    have hRc : R.card = 3 := by
      have := Finset.card_sdiff_add_card_eq_card hTN; rw [← hR] at this; omega
    have hTR : Disjoint T R := hR ▸ Finset.disjoint_sdiff
    have hNTR : T ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hTN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    have hPN : P G N = P G R + 2 * cr G T R := by
      rw [← hNTR, P_union hTR, P_of_indep hTind]; ring
    have hXs : ∑ y ∈ N, dg G y U = (dg G a U + dg G b U + dg G c U) + ∑ y ∈ R, dg G y U := by
      rw [← hNTR, Finset.sum_union hTR, hT, sum_three hab hac hbc]
    have hcrRN : cr G R N = cr G T R + P G R := by
      rw [← hNTR, cr_union_right hTR, cr_symm R T]; rfl
    have hRx : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := fun r hr => hx r (hRN hr)
    have hRsum : 5 * 3 ≤ ∑ r ∈ R, (dg G r U + dg G r N) := by
      calc 5 * 3 = ∑ _r ∈ R, 5 := by rw [Finset.sum_const, smul_eq_mul, hRc]
        _ ≤ _ := Finset.sum_le_sum hRx
    rw [Finset.sum_add_distrib] at hRsum
    have hcrRN' : ∑ r ∈ R, dg G r N = cr G R N := rfl
    have hPR := P_le (G := G) R
    rw [hRc] at hPR
    have p1 := cov2s a ha b hb c hc hab hac hbc nab nac nbc
    have p2 := cov2s a ha c hc b hb hac hab (Ne.symm hbc) nac nab (fun h => nbc h.symm)
    have p3 := cov2s b hb a ha c hc (Ne.symm hab) hbc hac (fun h => nab h.symm) nbc nac
    have hPR6 : P G R = 6 := by omega
    have hRq : Clq G R := clq_of_P (by rw [hRc]; omega)
    have hxa : dg G a U = 4 := by omega
    have hxb : dg G b U = 4 := by omega
    have hxc : dg G c U = 4 := by omega
    -- equality on `R`
    have hReq : ∀ r ∈ R, dg G r U + dg G r N = 5 := by
      have hle : ∀ r ∈ R, 5 ≤ dg G r U + dg G r N := hRx
      have hs : ∑ r ∈ R, (dg G r U + dg G r N) = ∑ _r ∈ R, 5 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hRc]; omega
      intro r hr
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs.symm r hr).symm
    -- a cross non-edge
    have hcrTR : cr G T R = dg G a R + dg G b R + dg G c R := by
      unfold cr; rw [hT, sum_three hab hac hbc]
    have key : ∀ t ∈ T, t ∈ N → dg G t U = 4 → dg G t R < 3 → False := by
      intro t htT htN ht4 ht3
      obtain ⟨r, hr, ntr⟩ := exists_nonadj (G := G) (v := t) (O := R) (by omega)
      have hrN : r ∈ N := hRN hr
      have hrT : r ∉ T := (Finset.mem_sdiff.mp (hR ▸ hr)).2
      have htr : t ≠ r := fun h => hrT (h ▸ htT)
      have hdrN : dg G r N = dg G r T + dg G r R := by rw [← hNTR, dg_union hTR]
      have hdrR : dg G r R = 2 := by rw [dg_clq_self hRq hr, hRc]
      have hdrT : 1 ≤ dg G r T := by
        by_contra h0
        have h0' : dg G r T = 0 := by omega
        have hI : Indep G (insert r T) :=
          indep_insert hTind (fun y hy => not_adj_of_dg_zero h0' hy)
        have := α4 _ (Finset.insert_subset hrN hTN) hI
        rw [Finset.card_insert_of_notMem hrT] at this
        omega
      have := cov2 t htN r hrN htr ntr
      have := hReq r hr
      omega
    have hmem : ∀ y, y ∈ ({a, b, c} : Finset V) ↔ y = a ∨ y = b ∨ y = c := by
      intro y; simp
    by_cases h1 : dg G a R < 3
    · exact key a (by rw [hT]; simp) ha hxa h1
    by_cases h2 : dg G b R < 3
    · exact key b (by rw [hT]; simp) hb hxb h2
    by_cases h3 : dg G c R < 3
    · exact key c (by rw [hT]; simp) hc hxc h3
    omega
  -- Case B: no three pairwise non-adjacent neighbours
  have hα2 : AlphaLe G N 2 := by
    intro S hS hI
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Finset.two_lt_card (s := S)).mp (by omega)
    exact hA ⟨a, hS ha, b, hS hb, c, hS hc, hab, hac, hbc, hI a ha b hb hab, hI a ha c hc hac,
      hI b hb c hc hbc⟩
  -- two disjoint non-adjacent pairs are impossible
  have B1 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ∀ d ∈ N, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → ¬ G.Adj a b → ¬ G.Adj c d → False := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd nab ncd
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = {a, b, c, d} := ⟨_, rfl⟩
    have hQN : Q ⊆ N := by
      intro y hy; simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hQc : Q.card = 4 := by
      rw [hQ, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    obtain ⟨R, hR⟩ : ∃ R : Finset V, R = N \ Q := ⟨_, rfl⟩
    have hRc : R.card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hQN; rw [← hR] at this; omega
    have hQR : Disjoint Q R := hR ▸ Finset.disjoint_sdiff
    have hNQR : Q ∪ R = N := hR ▸ Finset.union_sdiff_of_subset hQN
    have hRN : R ⊆ N := hR ▸ Finset.sdiff_subset
    obtain ⟨e, f, hef, hRef⟩ := Finset.card_eq_two.mp hRc
    have heR : e ∈ R := by rw [hRef]; simp
    have hfR : f ∈ R := by rw [hRef]; simp
    have heN : e ∈ N := hRN heR
    have hfN : f ∈ N := hRN hfR
    have hsQ : ∀ g : V → ℕ, ∑ y ∈ Q, g y = g a + g b + g c + g d := by
      intro g
      rw [hQ, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]; ring
    have hsR : ∀ g : V → ℕ, ∑ y ∈ R, g y = g e + g f := by
      intro g; rw [hRef, sum_two hef]
    have hsN : ∀ g : V → ℕ, ∑ y ∈ N, g y = (g a + g b + g c + g d) + (g e + g f) := by
      intro g; rw [← hNQR, Finset.sum_union hQR, hsQ, hsR]
    have hX := hsN (fun y => dg G y U)
    have q1 := cov2 a ha b hb hab nab
    have q2 := cov2 c hc d hd hcd ncd
    -- degree domination inside `N`
    have dom : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → ¬ G.Adj y z → 4 ≤ dg G y N + dg G z N := by
      intro y hy z hz hyz nyz
      have := cover_two_alpha2 (rest2_subset N y z) hy hz (p_not_mem_rest2 N y z)
        (q_not_mem_rest2 N y z) hyz nyz hα2
      have := card_rest2 hy hz hyz
      have := dg_mono (G := G) (v := y) (rest2_subset N y z)
      have := dg_mono (G := G) (v := z) (rest2_subset N y z)
      omega
    by_cases hadj : G.Adj e f
    · -- `P N = P Q + 2 + 2 cr Q R`
      have hPR : P G R = 2 := by
        rw [hRef, Finset.insert_eq, P_union (Finset.disjoint_singleton.mpr hef), P_singleton,
          P_singleton, cr_singleton_left, dg_singleton]; simp [hadj]
      have hPN : P G N = P G Q + P G R + 2 * cr G Q R := by rw [← hNQR, P_union hQR]
      have hcrRN : cr G R N = cr G Q R + P G R := by
        rw [← hNQR, cr_union_right hQR, cr_symm R Q]; rfl
      have hRx : 10 ≤ (dg G e U + dg G e N) + (dg G f U + dg G f N) := by
        have := hx e heN; have := hx f hfN; omega
      have hcrRN' : cr G R N = dg G e N + dg G f N := by unfold cr; rw [hsR]
      -- `P Q ≥ 4`
      have hab_cd : 2 ≤ dg G a {c, d} + dg G b {c, d} := by
        have := cover_two_alpha2 (A := {c, d}) (S := N)
          (Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)) ha hb
          (by simp [hac, had]) (by simp [hbc, hbd]) hab nab hα2
        rwa [Finset.card_pair hcd] at this
      have hPQ : 4 ≤ P G Q := by
        have hdisj2 : Disjoint ({a, b} : Finset V) {c, d} := by
          simp [hac, had, hbc, hbd, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd]
        have hQ2 : Q = ({a, b} : Finset V) ∪ {c, d} := by
          rw [hQ]; ext y
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
        rw [hQ2, P_union hdisj2]
        have : cr G ({a, b} : Finset V) {c, d} = dg G a {c, d} + dg G b {c, d} := by
          unfold cr; rw [sum_two hab]
        omega
      omega
    · -- `e`, `f` non-adjacent: three disjoint non-adjacent pairs
      have q3 := cov2 e heN f hfN hef hadj
      have hPN := hsN (fun y => dg G y N)
      have d1 := dom a ha b hb hab nab
      have d2 := dom c hc d hd hcd ncd
      have d3 := dom e heN f hfN hef hadj
      have : P G N = ∑ y ∈ N, dg G y N := rfl
      omega
  -- a non-adjacent pair
  have hNq : ¬ Clq G N := by
    intro hq; have := P_of_clq hq; rw [hNc] at this; omega
  obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair hNq
  have hOc : (rest2 N p q).card = 4 := by have := card_rest2 hp hq hpq; omega
  have hON := rest2_subset N p q
  have hpO := p_not_mem_rest2 N p q
  have hqO := q_not_mem_rest2 N p q
  by_cases hOq : Clq G (rest2 N p q)
  · by_cases hp4 : dg G p (rest2 N p q) = 4
    · exact k6 (insert p (rest2 N p q)) (Finset.insert_subset hp hON)
        (by rw [Finset.card_insert_of_notMem hpO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hp4, hOc]) y hy))
    by_cases hq4 : dg G q (rest2 N p q) = 4
    · exact k6 (insert q (rest2 N p q)) (Finset.insert_subset hq hON)
        (by rw [Finset.card_insert_of_notMem hqO]; omega)
        (clq_insert hOq (fun y hy _ => all_adj_of_dg (by rw [hq4, hOc]) y hy))
    have hp3 := dg_le_card (G := G) p (rest2 N p q)
    have hq3 := dg_le_card (G := G) q (rest2 N p q)
    obtain ⟨r, hr, npr⟩ := exists_nonadj (G := G) (v := p) (O := rest2 N p q) (by omega)
    obtain ⟨s, hs, nqs⟩ := exists_nonadj (G := G) (v := q) (O := rest2 N p q) (by omega)
    have hpr : p ≠ r := fun h => hpO (h ▸ hr)
    have hqs : q ≠ s := fun h => hqO (h ▸ hs)
    have hps : p ≠ s := fun h => hpO (h ▸ hs)
    have hqr : q ≠ r := fun h => hqO (h ▸ hr)
    have hrs : r ≠ s := by
      rintro rfl
      exact hA ⟨p, hp, q, hq, r, hON hr, hpq, hpr, hqr, npq, npr, nqs⟩
    exact B1 p hp r (hON hr) q hq s (hON hs) hpr hpq hps (Ne.symm hqr) hrs hqs npr nqs
  · obtain ⟨c, hc, d, hd, hcd, ncd⟩ := exists_nonadj_pair hOq
    have hpc : p ≠ c := fun h => hpO (h ▸ hc)
    have hpd : p ≠ d := fun h => hpO (h ▸ hd)
    have hqc : q ≠ c := fun h => hqO (h ▸ hc)
    have hqd : q ≠ d := fun h => hqO (h ▸ hd)
    exact B1 p hp q hq c (hON hc) d (hON hd) hpq hpc hpd hqc hqd hcd npq ncd

/-- Sneiderman's Proposition 4.1. -/
theorem Q19 {W : Finset V} (hA : Adm G W) (hc : W.card = 19) (hα : AlphaLe G W 3)
    (hP : P G W ≤ 132) : HasK6 G W := by
  by_contra hK
  obtain ⟨v, hv, hmin⟩ := exists_mindeg (G := G) (W := W) (Finset.card_pos.mp (by omega))
  have hmd := mindeg_le (G := G) hv hmin
  rw [hc] at hmd
  have hUα : AlphaLe G (nn G v W) 2 := alpha_nn hv hα
  have hUK : ¬ HasK6 G (nn G v W) := fun h => hK (h.mono (nn_subset v W))
  have hUc : (nn G v W).card = 18 - dg G v W := by have := card_split (G := G) hv; omega
  have hPU := P_ge_of_alpha2 hUα hUK
  rw [hUc] at hPU
  have hacc := accounting (G := G) hv hmin
  have hsplit := P_split (G := G) hv
  have hNq : dg G v W ≥ 5 → ¬ Clq G (nb G v W) :=
    fun h5 hq => hK (k6_of_nb hv subset_rfl (by rw [card_nb]; omega) hq)
  have hd6 : dg G v W ≤ 6 := by omega
  by_cases hd3 : dg G v W ≤ 3
  · generalize dg G v W = d at hacc hPU hd3
    interval_cases d <;> simp at hacc hPU <;> omega
  by_cases hd4 : dg G v W = 4
  · rw [hd4] at hUc hPU hacc
    simp at hPU hacc
    have hUne : (nn G v W).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hUne
    have h8 := dg_ge_of_alpha2 hx hUα hUK
    rw [hUc] at h8
    have hrest : ∀ y ∈ (nn G v W).erase x, 8 ≤ dg G y (nn G v W) := by
      intro y hy
      have := dg_ge_of_alpha2 (Finset.mem_of_mem_erase hy) hUα hUK
      omega
    have hsum := Finset.add_sum_erase (nn G v W) (fun y => dg G y (nn G v W)) hx
    have hsum2 : 8 * 13 ≤ ∑ y ∈ (nn G v W).erase x, dg G y (nn G v W) := by
      calc 8 * 13 = ∑ _y ∈ (nn G v W).erase x, 8 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hUc]
        _ ≤ _ := Finset.sum_le_sum hrest
    have hPUeq : P G (nn G v W) = ∑ y ∈ nn G v W, dg G y (nn G v W) := rfl
    have hx8 : dg G x (nn G v W) = 8 := by omega
    have hx5 : (nn G x (nn G v W)).card = 5 := by
      have := card_split (G := G) hx; omega
    exact terminal (hA.mono (nn_subset v W)) hUα hUK hx hx5 (by omega)
  by_cases hd5 : dg G v W = 5
  · obtain ⟨p, hp, q, hq, hpq, npq⟩ := exists_nonadj_pair (hNq (by omega))
    have h5 := pair5 (G := G) hv (fun x hx => hd5 ▸ hmin x hx) hp hq hpq npq hd5
    have hcov := cover_two (nn_subset v W) (nb_subset v W hp) (nb_subset v W hq)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hp)
      (Finset.disjoint_left.mp (disjoint_nb_nn v W) hq) hpq npq hα hK
    rw [hUc, hd5] at hcov
    rw [hd5] at hPU hsplit
    omega
  have hd6' : dg G v W = 6 := by omega
  rw [hd6'] at hUc hPU hsplit
  exact q19_six hv hd6' hUc (fun x hx => hd6' ▸ hmin x hx) hα hK (local_cap hA hv hd6')
    (by omega)

end Erdos617
