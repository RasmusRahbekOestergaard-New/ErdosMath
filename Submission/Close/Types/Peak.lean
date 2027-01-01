import Submission.Close.Types.Shift

/-! Probability of the prescribed type is at least the reciprocal
of the number of possible histograms. This also proves nonemptiness. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Types
open Finset Function

variable {I S K : Type} [Fintype I] (g : I → S) (w : S → K → ℝ)
variable [Fintype K] (hw : ∀ s k, 0 ≤ w s k)
variable (unit : ∀ s, ∑ k, w s k = 1)

include unit in
theorem normalized : ∑ x, mass g w x = 1 := by
  have e := Fintype.prod_sum (κ := fun _ : I => K) (fun i => w (g i))
  simpa only [mass,unit,prod_const_one] using e.symm

theorem opposing (u v : K → ℕ) (h : ∑ a, u a = ∑ a, v a) (hne : u ≠ v) :
    ∃ a, u a < v a := by
  by_contra! no
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  exact (ne_of_lt (sum_lt_sum (fun i _ => no i)
    ⟨a,mem_univ _,lt_of_le_of_ne (no a) (Ne.symm ha)⟩)) h.symm

include hw unit in
theorem unique {n h : S → K → ℕ} (hn : Center g w n)
    (hp : 0 < prob g w h) (best : ∀ t, prob g w t ≤ prob g w h) : h = n := by
  have ne : (fiber g h).Nonempty := by
    by_contra no
    rw [prob,not_nonempty_iff_eq_empty.mp no,sum_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,hx⟩ := ne
  have eq := (mem_filter.mp hx).2
  by_contra bad
  obtain ⟨s,hs⟩ := Function.ne_iff.mp bad
  have hsum : ∑ k, h s k = ∑ k, n s k := by
    rw [← eq,size,center_sum g w unit hn]
  obtain ⟨a,ha⟩ := opposing _ _ hsum.symm (Ne.symm hs)
  obtain ⟨b,hb⟩ := opposing _ _ hsum hs
  have ab : a ≠ b := fun e => by subst b; exact (not_lt.mpr ha.le) hb
  have l := mul_lt_mul_of_pos_left (gap g w hw hn h s a b ha hb) hp
  have r := (improve g w hw h s a b ab).trans
    (mul_le_mul_of_nonneg_right (best _) (mul_nonneg (by positivity) (hw s a)))
  exact (not_le.mpr l) r

variable [Fintype S]

def possibilities (I S K : Type) [Fintype I] [Fintype S] [Fintype K] :=
  (Fintype.card I + 1)^(Fintype.card K * Fintype.card S)

theorem possibilities_bound :
    (univ.image (hist g (K := K))).card ≤ possibilities I S K := by
  let U := univ.image (fun f : S → K → Fin (Fintype.card I + 1) =>
    fun s k => (f s k).val)
  have sub : univ.image (hist g (K := K)) ⊆ U := by
    intro h hh
    obtain ⟨x,_,rfl⟩ := mem_image.mp hh
    exact mem_image.mpr ⟨fun s k => ⟨hist g x s k,Nat.lt_succ_of_le
      (card_le_univ ((block g s).filter fun i => x i = k))⟩,mem_univ _,rfl⟩
  apply (card_le_card sub).trans
  unfold U
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_mul,possibilities]

include hw unit in
theorem peak [Nonempty K] {n : S → K → ℕ} (hn : Center g w n) :
    1 ≤ (possibilities I S K : ℝ) * prob g w n := by
  let H := univ.image (hist g (K := K))
  have e : ∑ z ∈ H, prob g w z = 1 := by
    rw [← normalized g w unit]
    have ht : ∀ x ∈ (univ : Finset (I → K)), hist g x ∈ H := fun x hx => mem_image_of_mem _ hx
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := univ) (t := H) (g := hist g) ht (mass g w))
    apply sum_congr rfl
    intro j _
    unfold prob fiber
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  obtain ⟨h,_,best⟩ := exists_max_image H (prob g w) (univ_nonempty.image _)
  have bound : 1 ≤ (H.card : ℝ) * prob g w h := by
    calc
      _ = ∑ z ∈ H, prob g w z := e.symm
      _ ≤ ∑ _z ∈ H, prob g w h := sum_le_sum best
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hp : 0 < prob g w h :=
    pos_of_mul_pos_right (zero_lt_one.trans_le bound) (by positivity)
  have high (z : S → K → ℕ) : prob g w z ≤ prob g w h := by
    by_cases a : z ∈ H
    · exact best _ a
    have em : fiber g z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hz : hist g x = z := by simpa [fiber] using hx
      exact a (mem_image.mpr ⟨x,mem_univ _,hz⟩)
    rw [prob,em,sum_empty]
    exact hp.le
  rw [← unique g w hw unit hn hp high]
  exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (possibilities_bound g)) hp.le)

end Close.Types
