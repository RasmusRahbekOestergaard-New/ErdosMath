import Rudin.Continuum.Case2Tools

/-!
# Case 2(ii) of §3

**Claim** (`case2ii_proof`). Let `W` be a section such that, for every strip `X` of `W` and
every separator `S` missing `A` with `X ∈ G(S)`, some `U ∈ G(S)` misses `B`. Let `S` be a
separator with the property of Lemma 4, missing `A`. Then every `U ∈ G(S)` contains some
`V ∈ G(S)` with `S ∩ V ∩ W ∩ closure B = ∅`.

Rudin's argument (p. 23–24) is repaired as follows. Fix `U ∈ G(S)` and let `I \ S = D ∪ F` be the
splitting of Lemma 4.

* If every strip of `W` has a strip missing `S ∩ U ∩ closure B`, Lemma 2 gives `V`.
* Otherwise some strip `X` of `W` has all its strips meeting `S ∩ U`. Then some horizontal
  segment of `W` inside `U` joins `D` to `F` (`cross_or_arc`: otherwise `X ⊆ S`, while `X` meets
  `D`). A block `P` across this segment has its ends in `D` and `F`, so `P ∈ G(S)` and `S ∩ P`
  separates `I` (`isSeparator_inter`). The piece strip `Z` of `W` that has `P` as a block is in
  `G(S ∩ P)` (`mem_G_of_isBlock`), so the hypothesis gives `J ∈ G(S ∩ P)` missing `B`.
  `J` meets `S ∩ P ⊆ U`. The arc of `J` through such a point is not inside `S`: its end lies in
  `S`, not in `P`, and `exit_point` would give a point of `P \ S` on it. So `cross_or_arc` gives a
  segment of `J` inside `U` from `D` to `F`, and a block `V` across it is in `G(S)`, lies in
  `U ∩ J`, and so misses `closure B`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem IsBlock.carrier_subset {V Z : Section Q} (h : V.IsBlock Z) : V.carrier ⊆ Z.carrier := by
  obtain ⟨hk, hi, hj⟩ := h
  refine inter_subset_inter_right _ (interior_mono ?_)
  intro z hz
  simp only [RudinSeq.Section.links, mem_iUnion₂] at hz ⊢
  obtain ⟨m, hm, hz⟩ := hz
  exact ⟨m, ⟨hi.trans hm.1, hm.2.trans hj⟩, hk ▸ hz⟩

/-- **Case 2(ii).** -/
theorem case2ii_proof {A B : Set E} (hB : B ⊆ Q.I) (W : Section Q)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by
  have hSc : IsClosed S := hS.1
  obtain ⟨D, F, hIDF, hDF, hDF', hsplit⟩ := hS4
  have hD' : D ⊆ Q.I \ S := by rw [hIDF]; exact subset_union_left
  have hF' : F ⊆ Q.I \ S := by rw [hIDF]; exact subset_union_right
  have hDS : Disjoint D S := disjoint_left.2 fun x hx => (hD' hx).2
  have hFS : Disjoint F S := disjoint_left.2 fun x hx => (hF' hx).2
  have hcov : Q.I \ S ⊆ D ∪ F := hIDF.le
  have hDFd : Disjoint D F := hDF.mono_left subset_closure
  -- `D` and `F` are open in `I`
  have hD : D = Q.I ∩ (S ∪ closure F)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨(hD' hx).1, ?_⟩, fun ⟨hxI, hx⟩ => ?_⟩
    · rintro (h | h)
      exacts [(hD' hx).2 h, disjoint_left.1 hDF' hx h]
    · rw [mem_compl_iff, mem_union, not_or] at hx
      rcases hcov ⟨hxI, hx.1⟩ with h | h
      exacts [h, absurd (subset_closure h) hx.2]
  have hF : F = Q.I ∩ (S ∪ closure D)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨(hF' hx).1, ?_⟩, fun ⟨hxI, hx⟩ => ?_⟩
    · rintro (h | h)
      exacts [(hF' hx).2 h, disjoint_left.1 hDF h hx]
    · rw [mem_compl_iff, mem_union, not_or] at hx
      rcases hcov ⟨hxI, hx.1⟩ with h | h
      exacts [absurd (subset_closure h) hx.2, h]
  have hOD : IsOpen (S ∪ closure F)ᶜ := (hSc.union isClosed_closure).isOpen_compl
  have hOF : IsOpen (S ∪ closure D)ᶜ := (hSc.union isClosed_closure).isOpen_compl
  -- disjoint open neighbourhoods of `D` and `F`
  obtain ⟨ND, NF, hND, hNF, hDN, hFN, hNN⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hDF hDF')
  have hcovN : Q.I \ S ⊆ ND ∪ NF := fun x hx => (hcov hx).imp (fun h => hDN h) (fun h => hFN h)
  have hGends : ∀ V : Section Q, ((V.end₀ ⊆ D ∧ V.end₁ ⊆ F) ∨ (V.end₀ ⊆ F ∧ V.end₁ ⊆ D)) →
      V ∈ Q.G S := by
    rintro V (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact mem_G_of_ends hSc hND hNF hNN hcovN
        (fun z hz => ⟨hDN (h0 hz), disjoint_left.1 hDS (h0 hz)⟩)
        (fun z hz => ⟨hFN (h1 hz), disjoint_left.1 hFS (h1 hz)⟩)
    · exact mem_G_of_ends hSc hNF hND hNN.symm (by rw [union_comm]; exact hcovN)
        (fun z hz => ⟨hFN (h0 hz), disjoint_left.1 hFS (h0 hz)⟩)
        (fun z hz => ⟨hDN (h1 hz), disjoint_left.1 hDS (h1 hz)⟩)
  have hsep : ∀ V : Section Q, ((V.end₀ ⊆ D ∧ V.end₁ ⊆ F) ∨ (V.end₀ ⊆ F ∧ V.end₁ ⊆ D)) →
      IsSeparator Q.I (S ∩ V.carrier) := by
    rintro V (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact isSeparator_inter hSc V hDF hDF' hDS hFS (fun z hz => hcov ⟨hz.1.1, hz.2⟩) h0 h1
    · exact isSeparator_inter hSc V (disjoint_comm.1 hDF') (disjoint_comm.1 hDF) hFS hDS
        (fun z hz => (hcov ⟨hz.1.1, hz.2⟩).symm) h0 h1
  intro U hU
  have hUS : S ∩ closure U.carrier ⊆ U.carrier := by
    rw [inter_closure_eq hU]; exact inter_subset_right
  set K' := W.carrier ∩ closure B ∩ U.carrier with hK'
  by_cases hA : ∀ X : Section Q, X.IsStrip W →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K' ∩ S = ∅
  · -- Lemma 2
    obtain ⟨V, hV, hVU, hVK⟩ := lemma2 (K := K') (V := W) (fun z hz => hz.1.1) hA U hU
    refine ⟨V, hV, hVU, eq_empty_of_forall_notMem fun z hz => ?_⟩
    have : z ∈ S ∩ V.carrier ∩ K' := ⟨hz.1, hz.2, hVU hz.1.2⟩
    rw [hVK] at this; exact this
  push Not at hA
  obtain ⟨X, hX, hXK⟩ := hA
  -- a crossing in `W`
  have hcross : Cross W U D F := by
    by_contra hnc
    obtain ⟨K, -, hKH, hXc⟩ := strip_heights hX
    set φ := (stage W.k).φ with hφ
    obtain ⟨hi1, hij, hL⟩ := Section.bounds W
    set T' := ⋂ x ∈ Ioo (W.i : ℝ) (W.j + 1), (Icc (0 : ℝ) 1 ∩ (fun t => φ (x, t)) ⁻¹' S)
      with hT'
    have hT'c : IsClosed T' := by
      refine isClosed_biInter fun x hx => ?_
      have hcont : ContinuousOn (fun t => φ (x, t)) (Icc (0 : ℝ) 1) :=
        (stage W.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => mem_rect_U W (Ioo_subset_Icc_self hx) ht)
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hSc
    have harc : ∀ t ∈ K, ∀ x ∈ Ioo (W.i : ℝ) (W.j + 1), φ (x, t) ∈ S := by
      intro t ht
      suffices htT : t ∈ T' by
        intro x hx; exact (mem_iInter₂.1 htT x hx).2
      rw [← hT'c.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hx₀ : ((W.i : ℝ) + (W.j + 1)) / 2 ∈ Ioo (W.i : ℝ) (W.j + 1) :=
        ⟨by linarith, by linarith⟩
      have hp : φ (((W.i : ℝ) + (W.j + 1)) / 2, t) ∈ X.carrier := by
        rw [hXc]; exact ⟨_, ⟨hx₀, ht⟩, rfl⟩
      obtain ⟨Z₀, hZ₀X, hZ₀⟩ := exists_strip_near hX hx₀ (hKH ht) hp hε
      obtain ⟨q, ⟨⟨hqZ, hqK⟩, hqS⟩⟩ := hXK Z₀ hZ₀X
      obtain ⟨x'', hx'', t'', ht'', hdist, rfl⟩ := hZ₀ q hqZ
      rcases cross_or_arc hSc hOD hD hOF hF hDFd hcov hsplit hUS W ht'' hx'' hqS hqK.2 with
        h | h
      · exact absurd h hnc
      · refine ⟨t'', mem_iInter₂.2 fun x hx => ⟨heights_subset_Icc W ht'', h x hx⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm]; exact hdist
    have hXS : X.carrier ⊆ S := by
      rw [hXc]; rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact harc t ht x hx
    obtain ⟨q, ⟨hqX, -⟩, hqS⟩ := hXK X (Section.IsStrip.refl X)
    obtain ⟨d, hdD, hdX⟩ := (hsplit X ⟨q, hqX, hqS⟩).1
    exact disjoint_left.1 hDS hdD (hXS hdX)
  -- the block `P` across the crossing
  obtain ⟨P, Z, hZW, hPZ, hPU, hPends⟩ := block_cross hOD hD hOF hF hcross
  have hPG := hGends P hPends
  have hZG : Z ∈ Q.G (S ∩ P.carrier) := mem_G_of_isBlock hS hPG hPZ
  obtain ⟨J, hJG, hJB⟩ := hW Z (S ∩ P.carrier) hZW (hsep P hPends)
    (hSA.mono_left inter_subset_left) hZG
  obtain ⟨s, ⟨hsS, hsP⟩, hsJ⟩ := G_inter_nonempty hJG
  have hsJ' := hsJ
  rw [carrier_eq] at hsJ'
  obtain ⟨⟨xs, t⟩, ⟨hxs, ht⟩, rfl⟩ := hsJ'
  rcases cross_or_arc hSc hOD hD hOF hF hDFd hcov hsplit hUS J ht hxs hsS (hPU hsP) with
    hc | harc
  · obtain ⟨V, Z', hZ'J, hVZ', hVU, hVends⟩ := block_cross hOD hD hOF hF hc
    refine ⟨V, hGends V hVends, hVU, eq_empty_of_forall_notMem fun z hz => ?_⟩
    have hzJ : z ∈ J.carrier := hZ'J.1 (IsBlock.carrier_subset hVZ' hz.1.2)
    obtain ⟨b, hb, hbB⟩ := _root_.mem_closure_iff.1 hz.2.2 _ isOpen_interior hzJ.2
    exact disjoint_left.1 hJB ⟨hB hbB, hb⟩ hbB
  · exfalso
    obtain ⟨hi1, hij, hL⟩ := Section.bounds J
    have hsubI : uIcc xs (J.i : ℝ) ⊆ Icc (J.i : ℝ) (J.j + 1) := by
      rw [uIcc_of_ge hxs.1.le]; exact fun x hx => ⟨hx.1, hx.2.trans hxs.2.le⟩
    have hend : (stage J.k).φ ((J.i : ℝ), t) ∈ S := by
      rw [← hSc.closure_eq]
      exact mem_closure_of_seg hxs.1 (fun x hx => ⟨hx.1, hx.2.trans hxs.2.le⟩)
        (heights_subset_Icc J ht) (fun x hx => harc x ⟨hx.1, hx.2.trans hxs.2⟩)
    have hendJ : (stage J.k).φ ((J.i : ℝ), t) ∈ J.ends := by
      left; rw [end₀_eq]; exact ⟨((J.i : ℝ), t), ⟨mem_singleton _, ht⟩, rfl⟩
    have hnotP : (stage J.k).φ ((J.i : ℝ), t) ∉ P.carrier := fun h =>
      disjoint_left.1 hJG.1 ⟨hend, h⟩ hendJ
    have hPS : S ∩ closure P.carrier ⊆ P.carrier := by
      rw [inter_closure_eq hPG]; exact inter_subset_right
    obtain ⟨p, hp, -, hpS, -⟩ := exit_point (g := fun x => (stage J.k).φ (x, t))
      (cont_seg J (heights_subset_Icc J ht) hsubI) (U := P.carrier) (O := interior P.links)
      isOpen_interior
      (fun x hx => ⟨fun h => h.2, fun h => ⟨mem_I_of_heights J (hsubI hx) ht, h⟩⟩) hSc
      (fun _ _ h1 h2 => hPS ⟨h2, h1⟩) hsP hsS (fun h => hnotP h.1)
    rw [uIcc_of_ge hxs.1.le] at hp
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h] at hpS; exact hpS hend
    · exact hpS (harc p ⟨h, hp.2.trans_lt hxs.2⟩)

end Plane

end

end Erdos910.Rudin
