import Submission.Close.Tensor.Load

namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

def scaleInit (scale : ℕ) : Code :=
  line [.const 4 1, .const 5 1, .const 6 scale, .copy 7 0]

def scaleEnd : Code := line [.bin 7 .sub 2 1, .const 9 15]

def scaleCode (scale : ℕ) : Code :=
  .seq (scaleInit scale)
    (.seq (.loop 7 (line [.bin 4 .mul 4 6, .bin 7 .sub 7 5])) scaleEnd)

variable {I m : Store} {s r w N d scale : ℕ}

/-- Rebuild scale^d after the matrix sweeps. This also handles scale=1.
Only d and the original two array pointers have to survive the sweeps. -/
theorem scale_run (I : Store) (r : ℕ) (hs : 16+N ≤ s) (hw : s ≤ w)
    (hd : d ≤ w) (hp : 0 < scale) (hscale : scale ≤ w) (hpow : scale^d ≤ w)
    (control : Controls m d 16 (16+N) (16+2*N)) :
    ∃ z, Run I r s w (scaleCode scale) m z (39*d+109) ∧
      z 4 = ↑(scale^d) ∧ z 5 = 1 ∧ z 7 = ↑N ∧ z 9 = 15 ∧ (∀ i, 16 ≤ i → z i = m i) := by
  obtain ⟨h0, h1, h2, _⟩ := control
  let m1 := Ram.set m 4 1
  have tr1 : Run I r s w (.atom (.const 4 1)) m m1 16 :=
    run_const (by omega) (by omega)
  let m2 := Ram.set m1 5 1
  have tr2 : Run I r s w (.atom (.const 5 1)) m1 m2 16 :=
    run_const (by omega) (by omega)
  let m3 := Ram.set m2 6 (scale:ℤ)
  have tr3 : Run I r s w (.atom (.const 6 scale)) m2 m3 16 :=
    run_const (by omega) (by omega)
  let m4 := Ram.set m3 7 (d:ℤ)
  have tr4 : Run I r s w (.atom (.copy 7 0)) m3 m4 16 :=
    run_copy (by omega) (by omega) (by simp [m3, m2, m1, Ram.set, Op.eval, h0] <;> omega) (by omega)
  have tr : Run I r s w (scaleInit scale) m m4 69 :=
    .seq tr1 (.seq tr2 (.seq tr3 (.seq tr4 .skip)))
  have pow : 1*scale^d ≤ w := by simpa using hpow
  obtain ⟨u, repeatPow, hu, other⟩ := pow_run (I := I) (r := r) (m := m4)
    (by omega : 16 ≤ s) hp (a := 1) (k := d) rfl rfl rfl rfl pow hd
  have hu1 : u 1 = 16 := (other 1 (by decide) (by decide)).trans h1
  have hu2 : u 2 = ↑(16+N) := (other 2 (by decide) (by decide)).trans h2
  have hu5 : u 5 = 1 := other 5 (by decide) (by decide)
  let v1 := Ram.set u 7 (N:ℤ)
  have last1 : Run I r s w (.atom (.bin 7 .sub 2 1)) u v1 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [Ram.set, Op.eval, hu2, hu1] <;> omega) (by omega)
  let v2 := Ram.set v1 9 15
  have last2 : Run I r s w (.atom (.const 9 15)) v1 v2 16 :=
    run_const (by omega) (by omega)
  have last : Run I r s w scaleEnd u v2 35 :=
    .seq last1 (.seq last2 .skip)
  rw [show 39*d+109 = 69+((39*d+3)+35+1)+1 by omega]
  refine ⟨v2, tr.seq (repeatPow.seq last), ?_, ?_, rfl, rfl, ?_⟩
  · simpa [v2, v1, Ram.set] using hu
  · simp [v2, v1, Ram.set, hu5]
  · intro i hi
    have h := other i (by omega) (by omega)
    simp [v2, v1, m4, m3, m2, m1, Ram.set, h, show i ≠ 9 by omega,
      show i ≠ 7 by omega, show i ≠ 6 by omega, show i ≠ 5 by omega, show i ≠ 4 by omega]

end Close.Dense
