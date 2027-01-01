import Submission.Close.Tensor.Scale

namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

def decodeStep : Code := line [.bin 11 .add 9 7, .load 10 11, .bin 10 .div 10 4,
  .store 11 10, .bin 7 .sub 7 5]

def decode (scale : ℕ) := Code.seq (scaleCode scale) (.loop 7 decodeStep)

variable {I m : Store} {s r w N d scale k : ℕ} {D : ℤ}

theorem divide_run (I : Store) (r : ℕ) (hs : 16+k ≤ s) (hw : s ≤ w)
    (hin : ∀ j < k, (m (16+j)).natAbs ≤ w) (hD : D ≠ 0)
    (h4 : m 4 = D) (h5 : m 5 = 1) (hk : m 7 = ↑k) (h9 : m 9 = 15) :
    ∃ z, Run I r s w (.loop 7 decodeStep) m z (90*k+3) ∧
      ∀ j, z (16+j) = if j < k then m (16+j) / D else m (16+j) := by
  induction k generalizing m with
  | zero => exact ⟨m, .stop (by omega) hk, by simp⟩
  | succ k ih =>
    have hx := hin k (by omega)
    have hq := (Int.natAbs_ediv_le_natAbs (m (16+k)) D).trans hx
    let m1 := Ram.set m 11 (↑(16+k) : ℤ)
    have tr1 : Run I r s w (.atom (.bin 11 .add 9 7)) m m1 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [Ram.set, Op.eval, h9, hk, h4, hD] <;> omega) (by omega)
    let m2 := Ram.set m1 10 (m (16+k))
    have tr2 : Run I r s w (.atom (.load 10 11)) m1 m2 16 :=
      run_load (a := 16+k) (by omega) (by omega) (by omega)
        rfl (by simp [m1, Ram.set, show 16+k ≠ 11 by omega]) hx
    let m3 := Ram.set m2 10 (m (16+k) / D)
    have tr3 : Run I r s w (.atom (.bin 10 .div 10 4)) m2 m3 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m2, m1, Ram.set, Op.eval, h9, hk, h4, hD] <;> omega) hq
    let m4 := Ram.set m3 (16+k) (m (16+k) / D)
    have tr4 : Run I r s w (.atom (.store 11 10)) m3 m4 16 :=
      run_store (a := (16+k)) (by omega) (by omega) (by omega)
        rfl rfl hq
    let m5 := Ram.set m4 7 (k:ℤ)
    have tr5 : Run I r s w (.atom (.bin 7 .sub 7 5)) m4 m5 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m4, m3, m2, m1, Ram.set, hk, h5, Op.eval, show (7:ℕ) ≠ 16+k by omega, show (5:ℕ) ≠ 16+k by omega]) (by omega)
    have tr : Run I r s w decodeStep m m5 86 :=
      .seq tr1 (.seq tr2 (.seq tr3 (.seq tr4 (.seq tr5 .skip))))
    have high (j : ℕ) : m5 (16+j) = if j = k then m (16+k)/D else m (16+j) := by
      simp [m5, m4, m3, m2, m1, Ram.set, show 16+j ≠ 7 by omega,
        show 16+j ≠ 10 by omega, show 16+j ≠ 11 by omega]
    have low (i : ℕ) (hi : i < 10) (ne : i ≠ 7) : m5 i = m i := by
      simp [m5, m4, m3, m2, m1, Ram.set, ne, show i ≠ 16+k by omega,
        show i ≠ 10 by omega, show i ≠ 11 by omega]
    have h' (j : ℕ) (hj : j < k) : (m5 (16+j)).natAbs ≤ w := by
      rw [high, if_neg hj.ne]
      exact hin j (by omega)
    obtain ⟨z, rest, out⟩ := ih (m := m5) (by omega) h'
      ((low 4 (by decide) (by decide)).trans h4) ((low 5 (by decide) (by decide)).trans h5)
      rfl ((low 9 (by decide) (by decide)).trans h9)
    rw [show 90*(k+1)+3 = 86+(90*k+3)+4 by omega]
    refine ⟨z, .next (by omega) (by omega) tr rest, ?_⟩
    intro j
    rw [out, high]
    by_cases hj : j < k
    · simp [hj, hj.ne, show j < k+1 by omega]
    · by_cases e : j = k
      · subst j
        simp
      · simp [hj, e, show ¬ j < k+1 by omega]

def decodeClock (N d : ℕ) := 39*d + 90*N + 113

theorem decode_run (I : Store) (r : ℕ) (hs : 16+N ≤ s) (hw : s ≤ w)
    (hd : d ≤ w) (hp : 0 < scale) (hscale : scale ≤ w) (hpow : scale^d ≤ w)
    (control : Controls m d 16 (16+N) (16+2*N)) (fit : Fits w m) :
    ∃ z, Run I r s w (decode scale) m z (decodeClock N d) ∧
      ∀ j < N, z (16+j) = m (16+j) / (scale:ℤ)^d := by
  obtain ⟨u, init, h4, h5, h7, h9, high⟩ := scale_run I r hs hw hd hp hscale hpow control
  have hm (j : ℕ) (_ : j < N) : (u (16+j)).natAbs ≤ w := by
    rw [high _ (by omega)]
    exact fit _
  have hD : (↑(scale^d) : ℤ) ≠ 0 := by
    have hpos : 0 < scale^d := Nat.pow_pos hp
    omega
  obtain ⟨z, step, out⟩ := divide_run I r hs hw hm hD h4 h5 h7 h9
  rw [show decodeClock N d = 39*d+109 + (90*N+3)+1 by unfold decodeClock; omega]
  refine ⟨z, .seq init step, ?_⟩
  intro j hj
  rw [out, if_pos hj, high _ (by omega), Nat.cast_pow]

end Close.Dense
