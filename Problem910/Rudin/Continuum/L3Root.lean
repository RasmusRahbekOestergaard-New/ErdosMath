import Rudin.Continuum.L3Tools
import Rudin.Continuum.BlockG

/-!
# The root box of Lemma 3

If `U ∈ G(S)`, then the box `(i + r, j + 1 - r) × H` of `U` is in `G(S)` for small `r > 0`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem exists_root_box {S : Set E} (hSc : IsClosed S) {U : Section Q} (hU : U ∈ Q.G S) :
    ∃ r > 0, (U.i : ℝ) + r < U.j + 1 - r ∧ GB U S ⟨U.i + r, U.j + 1 - r, heights U⟩ := by
  have hU' := hU
  obtain ⟨hSU, A, B, hAB, hdisj, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hU'
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hboxU : ∀ {s t : Set ℝ}, s ⊆ Icc (U.i : ℝ) (U.j + 1) → t ⊆ Icc 0 1 →
      s ×ˢ t ⊆ rect (stage U.k).L := fun hs ht => box_subset_rect U hs ht
  -- `S` stays away from the ends of `U`
  set K := (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) ∩ (stage U.k).φ ⁻¹' S
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_heights U)).of_isClosed_subset
      (((stage U.k).emb.cont.mono (hboxU subset_rfl (heights_subset_Icc U))).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod (isCompact_heights U)).isClosed hSc) inter_subset_left
  have hKend : ∀ p ∈ K, (U.i : ℝ) < p.1 ∧ p.1 < U.j + 1 := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hS'⟩
    refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
    · subst h
      have : (stage U.k).φ ((U.i : ℝ), y) ∈ U.end₀ := by
        rw [end₀_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inl this)
    · subst h
      have : (stage U.k).φ ((U.j : ℝ) + 1, y) ∈ U.end₁ := by
        rw [end₁_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩
      exact Set.disjoint_left.1 hSU hS' (Or.inr this)
  obtain ⟨ε, hε, hε2, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ p ∈ K, (U.i : ℝ) + ε ≤ p.1 ∧ p.1 ≤ U.j + 1 - ε := by
    by_cases hK : K.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hK
        (f := fun p : ℝ × ℝ => min (p.1 - U.i) (U.j + 1 - p.1)) (by fun_prop)
      have hpos : 0 < min (p₀.1 - U.i) (U.j + 1 - p₀.1) := by
        have := hKend p₀ hp₀; exact lt_min (by linarith) (by linarith)
      refine ⟨min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2), lt_min hpos (by norm_num),
        min_le_right _ _, fun p hp => ?_⟩
      have h1 := hmin hp
      simp only [mem_ofPred_eq] at h1
      have h2 : min (min (p₀.1 - U.i) (U.j + 1 - p₀.1)) (1 / 2) ≤
          min (p.1 - U.i) (U.j + 1 - p.1) := (min_le_left _ _).trans h1
      exact ⟨by linarith [h2.trans (min_le_left _ _)], by linarith [h2.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun p hp => absurd ⟨p, hp⟩ hK⟩
  have hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1), (x < U.i + ε ∨ U.j + 1 - ε < x) →
      ∀ y ∈ heights U, (stage U.k).φ (x, y) ∉ S := by
    intro x hx hxe y hy hS'
    have := hεK (x, y) ⟨⟨Ioo_subset_Icc_self hx, hy⟩, hS'⟩
    rcases hxe with h | h
    · linarith [this.1]
    · linarith [this.2]
  have TA := side_subset hA hB hOA hOB hdisj hAB hε hε2 (Or.inl rfl)
    (fun x hx y hy => hnoS x hx.1 (Or.inl hx.2.2) y hy)
    (by intro y hy; apply h0; rw [end₀_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  have TB := side_subset hB hA hOB hOA hdisj.symm (by rw [union_comm]; exact hAB) hε hε2
    (Or.inr rfl) (fun x hx y hy => hnoS x hx.1 (Or.inr hx.2.1) y hy)
    (by intro y hy; apply h1; rw [end₁_eq]; exact ⟨_, ⟨mem_singleton _, hy⟩, rfl⟩)
  -- the box
  set β : Box := ⟨U.i + ε / 2, U.j + 1 - ε / 2, heights U⟩ with hβdef
  have hβ : β.Ok U := ⟨by simp only [hβdef]; linarith, by simp only [hβdef]; linarith,
    by simp only [hβdef]; linarith, relOpen_heights U⟩
  obtain ⟨O', hO', hreg⟩ := hβ.reg_eq
  have hregU : β.reg U ⊆ U.carrier := hβ.reg_subset
  have hAU : A ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inl hw
  have hBU : B ⊆ U.carrier \ S := fun w hw => by rw [hAB]; exact Or.inr hw
  have hxA : ∀ x ∈ Ioo ((U.i : ℝ) + ε / 4) ((U.i : ℝ) + 3 * ε / 4), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := fun x hx y hy =>
    TA x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩ y hy
  have hxB : ∀ x ∈ Ioo ((U.j : ℝ) + 1 - 3 * ε / 4) ((U.j : ℝ) + 1 - ε / 4), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ B := fun x hx y hy =>
    TB x ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩ y hy
  refine ⟨ε / 2, by linarith, by linarith, ?_, A ∩ β.reg U, B ∩ β.reg U, ?_,
    hdisj.mono inter_subset_left inter_subset_left,
    ⟨OA ∩ O', hOA.inter hO', by rw [hA, hreg]; ext; simp only [mem_inter_iff]; tauto⟩,
    ⟨OB ∩ O', hOB.inter hO', by rw [hB, hreg]; ext; simp only [mem_inter_iff]; tauto⟩, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun w hwS hw => ?_
    rcases hw with ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ <;>
      rw [mem_singleton_iff] at hx <;> subst hx
    · exact (hAU (hxA _ ⟨by linarith, by linarith⟩ y hy)).2 hwS
    · exact (hBU (hxB _ ⟨by linarith, by linarith⟩ y hy)).2 hwS
  · ext w
    constructor
    · rintro ⟨hw, hwS⟩
      have : w ∈ A ∪ B := by rw [← hAB]; exact ⟨hregU hw, hwS⟩
      rcases this with h | h
      exacts [Or.inl ⟨h, hw⟩, Or.inr ⟨h, hw⟩]
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
      exacts [⟨hw, (hAU h).2⟩, ⟨hw, (hBU h).2⟩]
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    refine mem_closure_of_seg (s := (U.i : ℝ) + 3 * ε / 4) (by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (heights_subset_Icc U hy)
      fun x hx => by
        simp only at hx
        exact ⟨hxA x ⟨by linarith [hx.1], hx.2⟩ y hy,
          ⟨(x, y), ⟨⟨hx.1, show x < (U.j : ℝ) + 1 - ε / 2 by linarith [hx.2]⟩, hy⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hx; subst hx
    refine mem_closure_of_seg' (s := (U.j : ℝ) + 1 - 3 * ε / 4) (by linarith)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (heights_subset_Icc U hy)
      fun x hx => by
        simp only at hx
        exact ⟨hxB x ⟨hx.1, by linarith [hx.2]⟩ y hy,
          ⟨(x, y), ⟨⟨show (U.i : ℝ) + ε / 2 < x by linarith [hx.1], hx.2⟩, hy⟩, rfl⟩⟩

/-- The two end links of every chain contain one of `a`, `b`, `c`. -/
theorem end_links_bad (k : ℕ) : (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link 0) ∧
    (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by
  have key : ∀ {x y z : E}, x ∈ Q.bad → z ∈ Q.bad → (Q.Γ k).IsType x y z →
      (∃ w ∈ Q.bad, w ∈ (Q.Γ k).link 0) ∧
        (∃ w ∈ Q.bad, w ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by
    intro x y z hx hz ht
    rcases ht.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨⟨x, hx, interior_subset h0⟩, ⟨z, hz, interior_subset h1⟩⟩
    · exact ⟨⟨z, hz, interior_subset h0⟩, ⟨x, hx, interior_subset h1⟩⟩
  have ha : Q.a ∈ Q.bad := Or.inl rfl
  have hb : Q.b ∈ Q.bad := Or.inr (Or.inl rfl)
  have hc : Q.c ∈ Q.bad := Or.inr (Or.inr rfl)
  have h := Q.type k
  unfold CycType at h
  split at h
  · exact key ha hc h
  · exact key hb ha h
  · exact key hc hb h

/-- Every point of `I` other than `a`, `b`, `c` lies in a section. -/
theorem exists_section_mem {p : E} (hp : p ∈ Q.I) (hpb : p ∉ Q.bad) :
    ∃ W : Section Q, p ∈ W.carrier := by
  have ha : Q.a ∈ Q.bad := Or.inl rfl
  have hb : Q.b ∈ Q.bad := Or.inr (Or.inl rfl)
  have hc : Q.c ∈ Q.bad := Or.inr (Or.inr rfl)
  have hd : ∀ z ∈ Q.bad, 0 < dist p z := fun z hz =>
    dist_pos.2 fun h => hpb (h ▸ hz)
  set d := min (dist p Q.a) (min (dist p Q.b) (dist p Q.c)) with hddef
  have hd0 : 0 < d := lt_min (hd _ ha) (lt_min (hd _ hb) (hd _ hc))
  have hdz : ∀ z ∈ Q.bad, d ≤ dist p z := by
    rintro z (rfl | rfl | rfl)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd0
  -- the links containing `p` contain no special point
  have hlink : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → ∀ z ∈ Q.bad, z ∉ (Q.Γ k).link l := by
    intro l hl hpl z hz hzl
    obtain ⟨f, hf, -, hrange⟩ := (Q.Γ k).isTwoCell l hl
    have hbdd : Bornology.IsBounded ((Q.Γ k).link l) := by
      rw [← hrange]; exact (isCompact_range hf).isBounded
    have h1 := dist_le_diam_of_mem hbdd hpl hzl
    have h2 := Q.diam_lt k l hl
    linarith [hdz z hz]
  have hend := end_links_bad k
  have hnot0 : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → l ≠ 0 := by
    rintro l hl hpl rfl
    obtain ⟨z, hz, hzl⟩ := hend.1
    exact hlink 0 hl hpl z hz hzl
  have hnotL : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → l ≠ (Q.Γ k).len - 1 := by
    rintro l hl hpl rfl
    obtain ⟨z, hz, hzl⟩ := hend.2
    exact hlink _ hl hpl z hz hzl
  have hnobad : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l →
      Q.a ∉ (Q.Γ k).link l ∧ Q.b ∉ (Q.Γ k).link l ∧ Q.c ∉ (Q.Γ k).link l :=
    fun l hl hpl => ⟨hlink l hl hpl _ ha, hlink l hl hpl _ hb, hlink l hl hpl _ hc⟩
  have hp' := hp
  rw [I_eq k] at hp'
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp'
  obtain ⟨⟨hx0, hxL⟩, hy0, hy1⟩ := Islice_subset_orect _ _ hxy
  have hlen : (Q.Γ k).len = (stage k).L := rfl
  set l := ⌊x⌋₊ with hldef
  have hlx : (l : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxl : x < l + 1 := Nat.lt_floor_add_one x
  have hlL : l < (Q.Γ k).len := by
    rw [hlen]; exact_mod_cast hlx.trans_lt hxL
  have hpl : (stage k).φ (x, y) ∈ (Q.Γ k).link l :=
    ⟨(x, y), ⟨⟨hlx, hxl.le⟩, hy0.le, hy1.le⟩, rfl⟩
  have hl0 := hnot0 l hlL hpl
  have hlL' := hnotL l hlL hpl
  rcases eq_or_lt_of_le hlx with hxe | hxlt
  · -- `x` is an integer: use the links `l - 1` and `l`
    have hpl' : (stage k).φ (x, y) ∈ (Q.Γ k).link (l - 1) := by
      refine ⟨(x, y), ⟨⟨?_, ?_⟩, hy0.le, hy1.le⟩, rfl⟩
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hl1 := hnot0 (l - 1) (by omega) hpl'
    let W : Section Q :=
      { k := k, i := l - 1, j := l, one_le_i := by omega, i_le_j := by omega,
        j_lt := by omega,
        nobad := fun m hm1 hm2 => by
          rcases (show m = l - 1 ∨ m = l by omega) with rfl | rfl
          · exact hnobad _ (by omega) hpl'
          · exact hnobad _ hlL hpl }
    refine ⟨W, mem_carrier_of W ?_ ?_⟩
    · show x ∈ Ioo (((l - 1 : ℕ) : ℝ)) ((l : ℝ) + 1)
      rw [Nat.cast_sub (by omega)]; push_cast
      exact ⟨by linarith, by linarith⟩
    · refine (mem_Islice_iff W (x := x) ?_).1 hxy
      show x ∈ Icc (((l - 1 : ℕ) : ℝ)) ((l : ℝ) + 1)
      rw [Nat.cast_sub (by omega)]; push_cast
      exact ⟨by linarith, by linarith⟩
  · let W : Section Q :=
      { k := k, i := l, j := l, one_le_i := by omega, i_le_j := le_rfl,
        j_lt := by omega,
        nobad := fun m hm1 hm2 => by
          obtain rfl : m = l := by omega
          exact hnobad _ hlL hpl }
    refine ⟨W, mem_carrier_of W ⟨hxlt, hxl⟩ ((mem_Islice_iff W (x := x) ⟨hlx, hxl.le⟩).1 hxy)⟩

/-- Two points of the closure of a section at the same height lie in the same composant. -/
theorem mem_composant_of_height (U : Section Q) {x x' y : ℝ}
    (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1))
    (hy : y ∈ heights U) :
    (stage U.k).φ (x', y) ∈ composant Q.I ((stage U.k).φ (x, y)) := by
  have hsub : Icc (U.i : ℝ) (U.j + 1) ×ˢ {y} ⊆ rect (stage U.k).L :=
    box_subset_rect U subset_rfl (singleton_subset_iff.2 (heights_subset_Icc U hy))
  refine ⟨(stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ {y}), ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨(x', y), ⟨hx', mem_singleton _⟩, rfl⟩⟩
  · exact (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((stage U.k).emb.cont.mono hsub)
  · exact ((isConnected_Icc (by linarith [hx.1, hx.2])).prod isConnected_singleton).image _
      ((stage U.k).emb.cont.mono hsub)
  · exact ⟨(x, y), ⟨hx, mem_singleton _⟩, rfl⟩
  · rintro _ ⟨⟨x'', y'⟩, ⟨hx'', rfl⟩, rfl⟩
    exact mem_I_of_heights U hx'' hy
  · intro h
    have haI := Q.abc_mem_I.1
    rw [← h] at haI
    obtain ⟨⟨x'', y'⟩, ⟨hx'', rfl⟩, he⟩ := haI
    have hal : Q.a ∈ U.links := by
      rw [Section.links_eq, ← he]
      exact ⟨(x'', y'), ⟨hx'', heights_subset_Icc U hy⟩, rfl⟩
    obtain ⟨m, hm, hml⟩ := mem_iUnion₂.1 hal
    exact (U.nobad m hm.1 hm.2).1 hml

end Plane

end

end Erdos910.Rudin
