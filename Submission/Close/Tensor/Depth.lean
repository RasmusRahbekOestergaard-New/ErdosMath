import Submission.Close.Port
import Submission.Word3.KronPack

/-! Kernel input format. Cell 0 gives N = R^d, then two dense integer
vectors of length N. There are no other header words, bounds or tables. -/
namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

variable {I m : Store} {s r w a i j R N d : ℕ} {x : ℤ}

theorem readInput (hd : i < s) (hj : j < s) (ha : a < r)
    (hptr : m j = (a : ℤ)) (h : I a = x) (hw : x.natAbs ≤ w) :
    Run I r s w (.atom (.input i j)) m (Ram.set m i x) 16 := by
  have addr : Instr.access s r m (.input i j) := by
    simp only [Instr.access, hptr, Int.toNat_natCast]
    exact ⟨hd, hj, by omega, ha⟩
  have he : Instr.step (.input i j) I m = Ram.set m i x := by
    simp only [Instr.step, Instr.dest, Instr.value, hptr, Int.toNat_natCast, h]
  rw [← he]
  exact .atom addr (by simpa only [Instr.value, hptr, Int.toNat_natCast, h] using hw)

def init (R : ℕ) : Code :=
  line [.const 0 0, .input 4 0, .const 5 1, .const 6 R, .bin 7 .sub 4 5, .const 8 1]

def countStep : Code :=
  line [.bin 8 .mul 8 6, .bin 0 .add 0 5, .bin 7 .sub 4 8]

def depth (R : ℕ) := Code.seq (init R) (.loop 7 countStep)

theorem init_run (m : Store) (hs : 16 ≤ s) (hw : s ≤ w) (hr : 0 < r)
    (hR : R ≤ w) (hN : N ≤ w) (h0 : I 0 = ↑N) :
    ∃ z, Run I r s w (init R) m z 103 ∧ z 0 = 0 ∧ z 4 = ↑N ∧ z 5 = 1 ∧
      z 6 = ↑R ∧ z 7 = (N:ℤ)-1 ∧ z 8 = 1 := by
  let m1 := Ram.set m 0 0
  have tr1 : Run I r s w (.atom (.const 0 0)) m m1 16 :=
    run_const (by omega) (by omega)
  let m2 := Ram.set m1 4 (N:ℤ)
  have tr2 : Run I r s w (.atom (.input 4 0)) m1 m2 16 :=
    readInput (a := 0) (by omega) (by omega) (by omega)
      (by simp [m1, Ram.set, Op.eval] <;> omega) h0 (by omega)
  let m3 := Ram.set m2 5 1
  have tr3 : Run I r s w (.atom (.const 5 1)) m2 m3 16 :=
    run_const (by omega) (by omega)
  let m4 := Ram.set m3 6 (R:ℤ)
  have tr4 : Run I r s w (.atom (.const 6 R)) m3 m4 16 :=
    run_const (by omega) (by omega)
  let m5 := Ram.set m4 7 ((N:ℤ)-1)
  have tr5 : Run I r s w (.atom (.bin 7 .sub 4 5)) m4 m5 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m4, m3, m2, m1, Ram.set, Op.eval] <;> omega) (by omega)
  let m6 := Ram.set m5 8 1
  have tr6 : Run I r s w (.atom (.const 8 1)) m5 m6 16 :=
    run_const (by omega) (by omega)
  have tr : Run I r s w (init R) m m6 103 :=
    .seq tr1 (.seq tr2 (.seq tr3 (.seq tr4 (.seq tr5 (.seq tr6 .skip)))))
  refine ⟨m6, tr, ?_⟩
  simp [m6, m5, m4, m3, m2, m1, Ram.set]

theorem count_run (I : Store) (r : ℕ) (hs : 16 ≤ s) (hw : s ≤ w)
    (hR : 1 < R) (hN : R^d ≤ w) (h : i+j = d)
    (h0 : m 0 = ↑i) (h4 : m 4 = ↑(R^d)) (h5 : m 5 = 1)
    (h6 : m 6 = ↑R) (h7 : m 7 = (↑(R^d) : ℤ) - ↑(R^i)) (h8 : m 8 = ↑(R^i)) :
    ∃ z, Run I r s w (.loop 7 countStep) m z (56*j+3) ∧
      z 0 = ↑d ∧ z 4 = ↑(R^d) ∧ z 5 = 1 := by
  induction j generalizing i m with
  | zero =>
    have eq : i = d := by omega
    subst i
    exact ⟨m, .stop (by omega) (by omega), h0, h4, h5⟩
  | succ j ih =>
    have lt : R^i < R^d := Nat.pow_lt_pow_right hR (by omega)
    have le : R^(i+1) ≤ R^d := Nat.pow_le_pow_right (by omega) (by omega)
    have hd := fit_depth hR d
    let m1 := Ram.set m 8 (↑(R^(i+1)) : ℤ)
    have tr1 : Run I r s w (.atom (.bin 8 .mul 8 6)) m m1 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by rw [Op.eval, h8, h6, Nat.pow_succ, Nat.cast_mul]) (by omega)
    let m2 := Ram.set m1 0 (↑(i+1) : ℤ)
    have tr2 : Run I r s w (.atom (.bin 0 .add 0 5)) m1 m2 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m1, Ram.set, Op.eval, h0, h4, h5] <;> omega) (by omega)
    let m3 := Ram.set m2 7 ((↑(R^d) : ℤ) - ↑(R^(i+1)))
    have tr3 : Run I r s w (.atom (.bin 7 .sub 4 8)) m2 m3 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [m2, m1, Ram.set, Op.eval, h0, h4, h5] <;> omega) (by omega)
    have tr : Run I r s w countStep m m3 52 :=
      .seq tr1 (.seq tr2 (.seq tr3 .skip))
    have nextRun := ih (i := i+1) (m := m3) (by omega) rfl
      (by simp [m3, m2, m1, Ram.set, h4]) (by simp [m3, m2, m1, Ram.set, h5])
      (by simp [m3, m2, m1, Ram.set, h6]) rfl rfl
    obtain ⟨z, run, out⟩ := nextRun
    rw [show 56*(j+1)+3 = 52+(56*j+3)+4 by omega]
    exact ⟨z, .next (by omega) (by omega) tr run, out⟩

theorem depth_run (m : Store) (hs : 16 ≤ s) (hw : s ≤ w) (hr : 0 < r)
    (hR : 1 < R) (hRw : R ≤ w) (hN : R^d ≤ w) (h0 : I 0 = ↑(R^d)) :
    ∃ z, Run I r s w (depth R) m z (56*d+107) ∧ z 0 = ↑d ∧ z 4 = ↑(R^d) ∧ z 5 = 1 := by
  obtain ⟨v, start, h₀, h₄, h₅, h₆, h₇, h₈⟩ := init_run m hs hw hr hRw hN h0
  obtain ⟨z, code, post⟩ := count_run I r hs hw hR hN (i := 0) (j := d)
    (by omega) h₀ h₄ h₅ h₆ (by simpa using h₇) (by simpa using h₈)
  rw [show 56*d+107 = 103+(56*d+3)+1 by omega]
  exact ⟨z, .seq start code, post⟩

end Close.Dense
