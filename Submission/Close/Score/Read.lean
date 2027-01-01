import Submission.Close.Score.Scalar

/-! Membership of the score axes is computed from the current colors
and the current length of the prefix, not read from an oracle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Score
open Close.Color Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table BOne.Mixed Finset
open Word3 Word3.Ram BOne.Arrays

variable {X H E U W Z : Type} {l J : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] [Nonempty Z]
    {C : Context X} {n T : X → ℕ}
    {L : (x : X) → Grid (n x) H E U W} (P : Rule Z U W) {m : (x : X) → Ax (n x) Z}

theorem read_bit {p : X → Prop} [DecidablePred p] (h : Tests C p) :
    Fast C (fun x => (flag (p x) : ℤ)) := by
  have a : Fast C (fun x => (boolNat (p x) : ℤ)) := h
  exact a.change fun x => by by_cases k : p x <;> simp [boolNat,flag,k]

theorem grade_test (w : Width C n) (p : NatFast C T)
    {u : (x : X) → Ax (n x) (Pattern l J)} (h : Series C u) :
    Tests C (fun x => active (T x) (u x)) := by
  have k := Displacement.compute
    (v := fun x (i : Balance.Cells (n x) l) => u x i.1 i.2) w h p
  have zero : Tests C (fun x =>
      Face.Kernel.K J (T x) (fun i : Balance.Cells (n x) l => (u x i.1 i.2).val) = 0) :=
    k.eq (Fast.const C 0)
  have nontrivial := (all_read w h (fun v => ∀ j, (v j).val = 0)).not
  exact Tests.change (zero.not.and nontrivial) (fun _ => Iff.rfl)

theorem color_fields (r : Banks C n L) {i : (x : X) → Ax (n x) (Paint H E U W)}
    (u : Series C i) : Fields C (n := n) L (fun x => point (i x)) :=
  r C.self _ (u.map (fun p => p.1.1.1)) (u.map (fun p => p.1.1.2))

theorem read_left (w : Width C n) (r : Banks C n L) :
    Access C n (fun x => bit (fun a => a = left (L x) (point a))) := by
  intro Y B π e a ha
  have u := color_fields (r.pull e) ha
  exact read_bit (same_series (w.pull e) ha
    (((ha.map (fun p => p.1.1)).pair u.leftU).pair u.leftW))

theorem read_right (w : Width C n) (r : Banks C n L) :
    Access C n (fun x => bit (fun b => b = right (L x) (point b))) := by
  intro Y B π e a ha
  have u := color_fields (r.pull e) ha
  exact read_bit (same_series (w.pull e) ha
    (((ha.map (fun p => p.1.1)).pair u.rightU).pair u.rightW))

theorem read_out (l J : ℕ) (w : Width C n) (r : Banks C n L)
    (p : NatFast C T) (h : Series C m) :
    Access C n (fun x => bit (demanded (l := l) (J := J) (L x) P (m x) (T x))) := by
  intro Y B π e q hq
  have w' := w.pull e
  have mode := h.pull e
  have old := color_fields (r.pull e) (hq.map Prod.snd)
  have live := grade_test w' (e.nat p) (hq.map (fun o => o.1.1))
  have same := same_series w' (hq.map (fun o => o.1.2)) mode
  have scan := all_read w' (mode.pair ((hq.map (fun o => o.2.1.2)).pair old.targetU))
    (fun t => P.front t.1 t.2.1 t.2.2)
  have tail := same_series w' (hq.map (fun o => o.2.2)) old.targetW
  apply read_bit
  exact Tests.change (live.and (same.and (scan.and tail))) (fun _ => Iff.rfl)

end Close.Score
