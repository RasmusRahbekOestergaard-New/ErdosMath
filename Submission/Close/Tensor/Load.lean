import Submission.Close.Tensor.Depth

namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

def pointers : Code :=
  line [.const 1 16, .bin 2 .add 1 4, .bin 3 .add 2 4, .bin 7 .add 4 4, .const 9 15]

def copyStep : Code :=
  line [.input 10 7, .bin 11 .add 9 7, .store 11 10, .bin 7 .sub 7 5]

def load (R : ℕ) := Code.seq (depth R) (.seq pointers (.loop 7 copyStep))

variable {I m : Store} {s r w R N d k : ℕ}

theorem pointers_run (I : Store) (r : ℕ) (hs : 16+2*N ≤ s) (hw : s ≤ w)
    (h0 : m 0 = ↑d) (h4 : m 4 = ↑N) (h5 : m 5 = 1) :
    ∃ z, Run I r s w pointers m z 86 ∧ Controls z d 16 (16+N) (16+2*N) ∧
      z 5 = 1 ∧ z 7 = ↑(2*N) ∧ z 9 = 15 := by
  let m1 := Ram.set m 1 16
  have tr1 : Run I r s w (.atom (.const 1 16)) m m1 16 :=
    run_const (by omega) (by omega)
  let m2 := Ram.set m1 2 (↑(16+N) : ℤ)
  have tr2 : Run I r s w (.atom (.bin 2 .add 1 4)) m1 m2 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m1, Ram.set, Op.eval, h4] <;> omega) (by omega)
  let m3 := Ram.set m2 3 (↑(16+2*N) : ℤ)
  have tr3 : Run I r s w (.atom (.bin 3 .add 2 4)) m2 m3 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m2, m1, Ram.set, Op.eval, h4] <;> omega) (by omega)
  let m4 := Ram.set m3 7 (↑(2*N) : ℤ)
  have tr4 : Run I r s w (.atom (.bin 7 .add 4 4)) m3 m4 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m3, m2, m1, Ram.set, Op.eval, h4] <;> omega) (by omega)
  let m5 := Ram.set m4 9 15
  have tr5 : Run I r s w (.atom (.const 9 15)) m4 m5 16 :=
    run_const (by omega) (by omega)
  have tr : Run I r s w pointers m m5 86 :=
    .seq tr1 (.seq tr2 (.seq tr3 (.seq tr4 (.seq tr5 .skip))))
  refine ⟨m5, tr, ?_⟩
  simp [m5, m4, m3, m2, m1, Ram.set, Controls, h0, h5]

/-- The loop runs backwards. It leaves every cell beyond the copied
prefix unchanged, even for the last iteration k = 0. -/
theorem copy_run (hs : 16+k ≤ s) (hw : s ≤ w) (hr : k < r)
    (hin : ∀ j < k, (I (j+1)).natAbs ≤ w)
    (h5 : m 5 = 1) (hk : m 7 = ↑k) (h9 : m 9 = 15) :
    ∃ z, Run I r s w (.loop 7 copyStep) m z (73*k+3) ∧
      (∀ i < 4, z i = m i) ∧ (∀ j, z (16+j) = if j < k then I (j+1) else m (16+j)) := by
  induction k generalizing m with
  | zero => exact ⟨m, .stop (by omega) hk, fun _ _ => rfl, by simp⟩
  | succ k ih =>
    let m1 := Ram.set m 10 (I (k+1))
    have tr1 : Run I r s w (.atom (.input 10 7)) m m1 16 :=
      readInput (a := k+1) (by omega) (by omega) (by omega)
        hk rfl (hin k (by omega))
    let m2 := Ram.set m1 11 (↑(16+k) : ℤ)
    have tr2 : Run I r s w (.atom (.bin 11 .add 9 7)) m1 m2 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m1, Ram.set, Op.eval, hk, h9] <;> omega) (by omega)
    let m3 := Ram.set m2 (16+k) (I (k+1))
    have tr3 : Run I r s w (.atom (.store 11 10)) m2 m3 16 :=
      run_store (a := (16+k)) (by omega) (by omega) (by omega)
        rfl rfl (hin k (by omega))
    let m4 := Ram.set m3 7 (k:ℤ)
    have tr4 : Run I r s w (.atom (.bin 7 .sub 7 5)) m3 m4 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m3, m2, m1, Ram.set, hk, h5, Op.eval, show (7:ℕ) ≠ 16+k by omega, show (5:ℕ) ≠ 16+k by omega]) (by omega)
    have tr : Run I r s w copyStep m m4 69 :=
      .seq tr1 (.seq tr2 (.seq tr3 (.seq tr4 .skip)))
    have low : ∀ i < 4, m4 i = m i := by
      intro i hi
      simp [m4, m3, m2, m1, Ram.set, show i ≠ 7 by omega, show i ≠ 16+k by omega,
        show i ≠ 11 by omega, show i ≠ 10 by omega]
    have h5' : m4 5 = 1 := by
      simp [m4, m3, m2, m1, Ram.set, show (5:ℕ) ≠ 16+k by omega, h5]
    have h9' : m4 9 = 15 := by
      simp [m4, m3, m2, m1, Ram.set, show (9:ℕ) ≠ 16+k by omega, h9]
    obtain ⟨z, rest, kz, out⟩ := ih (m := m4) (by omega) (by omega)
      (fun j hj => hin j (by omega)) h5' rfl h9'
    rw [show 73*(k+1)+3 = 69+(73*k+3)+4 by omega]
    refine ⟨z, .next (by omega) (by omega) tr rest,
      fun i hi => (kz i hi).trans (low i hi), ?_⟩
    intro j
    rw [out]
    by_cases h : j < k
    · rw [if_pos h, if_pos (show j < k+1 by omega)]
    · rw [if_neg h]
      by_cases e : j = k
      · subst j
        rw [if_pos (by omega)]
        simp [m4, m3, Ram.set, show 16+k ≠ 7 by omega]
      · rw [if_neg (by omega)]
        simp [m4, m3, m2, m1, Ram.set, e, show 16+j ≠ 7 by omega,
          show 16+j ≠ 11 by omega, show 16+j ≠ 10 by omega]

def loadClock (R d : ℕ) := 56*d + 146*R^d + 198

theorem load_run (m : Store) (hR : 1 < R) (hs : 16+2*R^d ≤ s)
    (hw : s ≤ w) (hRw : R ≤ w) (hr : 2*R^d < r) (h0 : I 0 = ↑(R^d))
    (hin : ∀ j < 2*R^d, (I (j+1)).natAbs ≤ w) :
    ∃ z, Run I r s w (load R) m z (loadClock R d) ∧
      Controls z d 16 (16+R^d) (16+2*R^d) ∧ (∀ j < 2*R^d, z (16+j) = I (j+1)) := by
  obtain ⟨v, dRun, hv, h4, h5⟩ := depth_run m (by omega : 16 ≤ s) hw
    (by omega : 0 < r) hR hRw (by omega) h0
  obtain ⟨u, pRun, hu, hu5, hu7, hu9⟩ := pointers_run I r hs hw hv h4 h5
  obtain ⟨z, copy, kz, out⟩ := copy_run hs hw hr hin hu5 hu7 hu9
  have e : loadClock R d = 56*d+107 + (86+(73*(2*R^d)+3)+1) + 1 := by
    unfold loadClock
    omega
  rw [e]
  exact ⟨z, .seq dRun (.seq pRun copy), hu.move kz, fun j hj => (out j).trans (if_pos hj)⟩

end Close.Dense
