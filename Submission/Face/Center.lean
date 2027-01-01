import Submission.Face.Metric
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-! Existence of a minimizer on a complete space satisfying the segment
inequality. No local compactness, uniqueness, or projection theorem is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter Topology

namespace Face
variable {X : Type*} [MetricSpace X]

private theorem midpoint_dist {x y z : X}
    (cn : ∀ p : X, dist z p ^ 2 ≤ (1-1/2) * dist x p ^ 2 + 1/2 * dist y p ^ 2 -
      (1/2) * (1-1/2) * dist x y ^ 2) (p : X) :
    dist z p ≤ (dist x p + dist y p)/2 := by
  have h₁ := dist_triangle x y p
  have h₂ := dist_triangle y x p
  rw [dist_comm y x] at h₂
  have e := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  have sq : dist z p ^ 2 ≤ ((dist x p + dist y p)/2)^2 := by
    linarith only [cn p,e]
  by_contra h
  have gt := lt_of_not_ge h
  have hp : 0 < dist z p + (dist x p + dist y p)/2 :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_lt (by positivity) gt) (by positivity)
  linarith only [mul_pos (sub_pos.mpr gt) hp,sq]

namespace Sites
variable (T : Sites X)

private theorem midpoint_level (H : HasChords X) {u v w c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {x y : X} (hx : T.cost u v w x ≤ c) (hy : T.cost u v w y ≤ c) :
    ∃ z : X, T.cost u v w z ≤ c ∧
      4 * dist z T.A ^ 2 + dist x y ^ 2 ≤ 2 * (dist x T.A ^ 2 + dist y T.A ^ 2) := by
  obtain ⟨z,_,_,cn⟩ := H x y (1/2) (by norm_num) (by norm_num)
  refine ⟨z,?_,by linarith only [cn T.A]⟩
  have h := midpoint_dist cn
  unfold cost at hx hy ⊢
  linarith only [hx,hy,mul_le_mul_of_nonneg_left (h T.A) hu,
    mul_le_mul_of_nonneg_left (h T.B) hv,mul_le_mul_of_nonneg_left (h T.C) hw]

private def tol (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

private theorem tol_mono {i j : ℕ} (h : i ≤ j) : tol j ≤ tol i := by
  unfold tol
  apply one_div_le_one_div_of_le (by positivity)
  have he : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  exact add_le_add he le_rfl

private theorem tol_limit : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A sequence of almost-projections onto nested sublevels is Cauchy.
R is the supremum of the squared projection radii. -/
private theorem center_cauchy (H : HasChords X) {u v w b R : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (r : ℕ → ℝ)
    (hR : R = sSup (Set.range r))
    (hr : ∀ i y, T.cost u v w y ≤ b + tol i → r i ≤ dist y T.A ^ 2)
    (x : ℕ → X) (hx : ∀ i, T.cost u v w (x i) ≤ b + tol i)
    (hd : ∀ i, dist (x i) T.A ^ 2 ≤ R + tol i) : CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 < ε^2/16 := by positivity
  have ms : R - ε^2/16 < sSup (Set.range r) := by rw [← hR]; exact sub_lt_self _ hδ
  obtain ⟨_,⟨N,rfl⟩,hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty r) ms
  obtain ⟨M,hM⟩ := eventually_atTop.1 (tol_limit.eventually (gt_mem_nhds hδ))
  refine ⟨max N M,?_⟩
  intro i hi j hj
  have down (l : ℕ) (hl : max N M ≤ l) : T.cost u v w (x l) ≤ b + tol N :=
    (hx l).trans (add_le_add le_rfl (tol_mono ((le_max_left _ _).trans hl)))
  obtain ⟨z,hz,hs⟩ := T.midpoint_level H hu hv hw (down i hi) (down j hj)
  have ti : tol i < ε^2/16 := hM i ((le_max_right _ _).trans hi)
  have tj : tol j < ε^2/16 := hM j ((le_max_right _ _).trans hj)
  have he : dist (x i) (x j) ^ 2 < ε^2 := by
    linarith only [hN,hr N z hz,hs,hd i,hd j,ti,tj,hδ]
  by_contra h
  exact (not_le_of_gt he) (pow_le_pow_left₀ hε.le (le_of_not_gt h) 2)

/-- On a complete space the center interface follows from the segment axiom. -/
theorem centers [CompleteSpace X] (H : HasChords X) : T.HasCenters := by
  intro u v w hu hv hw
  let b := T.best u v w
  let level (i : ℕ) : Set ℝ :=
    (fun x : X => dist x T.A ^ 2) '' {x | T.cost u v w x ≤ b + tol i}
  have near (i : ℕ) : ∃ x : X, T.cost u v w x ≤ b + tol i := by
    have h : sInf (Set.range (T.cost u v w)) < b + tol i := lt_add_of_pos_right b (tol_pos i)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
      (show (Set.range (T.cost u v w)).Nonempty from ⟨_,Set.mem_range_self T.A⟩) h
    exact ⟨x,hx.le⟩
  have hn (i : ℕ) : (level i).Nonempty := by
    obtain ⟨x,hx⟩ := near i
    exact ⟨_,x,hx,rfl⟩
  have hl (i : ℕ) : BddBelow (level i) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact sq_nonneg _
  let r (i : ℕ) := sInf (level i)
  have hr (i : ℕ) (x : X) (hx : T.cost u v w x ≤ b + tol i) :
      r i ≤ dist x T.A ^ 2 := csInf_le (hl i) ⟨x,hx,rfl⟩
  have hb : BddAbove (Set.range r) := by
    refine ⟨((b+1)/u)^2,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := near i
    have ht : tol i ≤ 1 := by simpa [tol] using tol_mono (Nat.zero_le i)
    have hd : dist x T.A ≤ (b+1)/u := by
      apply (le_div_iff₀ hu).mpr
      unfold cost at hx
      linarith only [hx,ht,mul_nonneg hv.le (show 0 ≤ dist x T.B from dist_nonneg),
        mul_nonneg hw.le (show 0 ≤ dist x T.C from dist_nonneg)]
    exact (hr i x hx).trans (pow_le_pow_left₀ dist_nonneg hd 2)
  let R := sSup (Set.range r)
  have close (i : ℕ) :
      ∃ y : X, T.cost u v w y ≤ b + tol i ∧ dist y T.A ^ 2 ≤ R + tol i := by
    have hrR : r i ≤ R := le_csSup hb (Set.mem_range_self i)
    have hlt : sInf (level i) < R + tol i := hrR.trans_lt (lt_add_of_pos_right _ (tol_pos i))
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := exists_lt_of_csInf_lt (hn i) hlt
    exact ⟨y,hy,hd.le⟩
  let x (i : ℕ) := Classical.choose (close i)
  have hx (i : ℕ) : T.cost u v w (x i) ≤ b + tol i := (Classical.choose_spec (close i)).1
  have hd (i : ℕ) : dist (x i) T.A ^ 2 ≤ R + tol i := (Classical.choose_spec (close i)).2
  have hc := T.center_cauchy H hu.le hv.le hw.le r (R := R) rfl hr x hx hd
  obtain ⟨o,ho⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨o,le_antisymm ?_ (T.best_le hu.le hv.le hw.le o)⟩
  have hdlim (p : X) : Tendsto (fun i => dist (x i) p) atTop (𝓝 (dist o p)) :=
    ho.dist tendsto_const_nhds
  have hcost : Tendsto (fun i => T.cost u v w (x i)) atTop (𝓝 (T.cost u v w o)) :=
    ((tendsto_const_nhds.mul (hdlim T.A)).add (tendsto_const_nhds.mul (hdlim T.B))).add
      (tendsto_const_nhds.mul (hdlim T.C))
  have hup : Tendsto (fun i => b + tol i) atTop (𝓝 b) := by
    simpa only [add_zero] using (tendsto_const_nhds :
      Tendsto (fun _i : ℕ => b) atTop (𝓝 b)).add tol_limit
  exact le_of_tendsto_of_tendsto' hcost hup hx

end Sites
end Face
