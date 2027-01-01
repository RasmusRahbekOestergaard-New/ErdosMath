/- Adapted from the steps and code layout of Boost.CompCode by Tao He,
Apache-2.0. Here composition preserves all future address checks. -/
import Submission.Close.Meter

namespace Close.Meter
open Boost Boost.RAM EndStatement

variable {B H W t u pc mid dst : ℕ} {p q : Cmd} {s v z : State} {P : List Instr}
  {m m' m'' : Memory W}

def Track (P : List Instr) (H pc : ℕ) (m : Memory W) (dst : ℕ) (m' : Memory W) (t : ℕ) :=
  ∃ c ≤ t, ∀ fuel, Safe P H fuel dst m' → Safe P H (c+fuel) pc m

theorem Track.refl (P H pc) (m : Memory W) : Track P H pc m pc m 0 :=
  ⟨0,le_rfl,by simp⟩

theorem Track.trans (a : Track P H pc m mid m' t) (b : Track P H mid m' dst m'' u) :
    Track P H pc m dst m'' (t+u) := by
  obtain ⟨c,hc,ac⟩ := a
  obtain ⟨d,hd,bd⟩ := b
  refine ⟨c+d,Nat.add_le_add hc hd,fun fuel h => ?_⟩
  rw [Nat.add_assoc]
  exact ac _ (bd _ h)

theorem Track.mono (a : Track P H pc m dst m' t) (h : t ≤ u) : Track P H pc m dst m' u := by
  obtain ⟨c,hc,ac⟩ := a
  exact ⟨c,hc.trans h,ac⟩

theorem Track.one (h : ∀ fuel, Safe P H fuel dst m' → Safe P H (fuel+1) pc m) :
    Track P H pc m dst m' 1 :=
  ⟨1,le_rfl,fun fuel => by rw [Nat.add_comm]; exact h fuel⟩

theorem Track.jump (H : ℕ) {j : ℤ} (a : At P pc [.bltz j dst]) (h : (m j).toInt < 0) :
    Track P H pc m dst m 1 := by
  apply Track.one
  intro f ok
  rw [Safe, check, a.get]
  exact ⟨by simp [dynamic, indirect], by simpa [h, Safe] using ok⟩

theorem Track.pass (H : ℕ) {j : ℤ} (a : At P pc [.bltz j dst]) (h : ¬ (m j).toInt < 0) :
    Track P H pc m (pc+1) m 1 := by
  apply Track.one
  intro f ok
  rw [Safe, check, a.get]
  exact ⟨by simp [dynamic, indirect], by simpa [h, Safe] using ok⟩

theorem trace (a : Trace B H p s z t) (hw : 0 < W) (hb : B < 2^(W-1))
    (hone : 1 ≤ B) (hsp : H ≤ B) (atp : At P pc (p.code pc)) :
    Track P H pc (flat W s) (pc + p.span) (flat W z) t := by
  have h1 := hone.trans_lt hb
  induction a generalizing pc with
  | skip => exact Track.refl _ _ _ _
  | one s r _ =>
    apply Track.one
    intro fuel ok
    rw [Safe, check, atp.get]
    rw [flat_put] at ok
    exact ⟨by simp [dynamic, indirect], ok⟩
  | mov s r j _ =>
    apply Track.one
    intro fuel ok
    rw [Safe, check, atp.get]
    rw [flat_put] at ok
    refine ⟨by simp [dynamic, indirect], ?_⟩
    change check P _ fuel (pc+1) (wr _ _ (flat W s (rr j) + 0#W))
    rw [BitVec.add_zero]
    exact ok
  | size s r _ ha =>
    apply Track.one
    intro fuel ok
    rw [Safe, check, atp.get]
    rw [flat_put] at ok
    have h0 : (flat W s (-2)).toInt = 0 := BitVec.toInt_zero
    refine ⟨?_, ?_⟩
    · simp only [dynamic, indirect, List.mem_singleton]
      intro i hi
      exact ⟨0,ha,hi.trans h0⟩
    · change check P _ fuel (pc+1) (wr _ _ (flat W s (flat W s (-2)).toInt))
      rw [h0]
      exact ok
  | bin s op r j k _ =>
    apply Track.one
    intro fuel ok
    rw [flat_put] at ok
    cases op <;> rw [Safe, check, atp.get] <;>
      refine ⟨by simp [dynamic, indirect], ?_⟩ <;>
      simp only [Arith.eval, BitVec.ofInt_add, of_sub, BitVec.ofInt_mul] at ok <;> exact ok
  | @load s r j addr ha h _ =>
    have he : (flat W s (rr j)).toInt = addr := by
      rw [flat_reg, ha, signed hw (by omega)]
    apply Track.one
    intro fuel ok
    rw [Safe, check, atp.get]
    rw [flat_put] at ok
    refine ⟨?_, ?_⟩
    · simp only [dynamic, indirect, List.mem_singleton]
      intro i hi
      exact ⟨addr,h,hi.trans he⟩
    · change check P _ fuel (pc+1) (wr _ _ (flat W s (flat W s (rr j)).toInt))
      rw [he]
      exact ok
  | @store s j k addr ha h _ =>
    have he : (flat W s (rr j)).toInt = addr := by
      rw [flat_reg, ha, signed hw (by omega)]
    apply Track.one
    intro fuel ok
    rw [Safe, check, atp.get]
    rw [flat_write] at ok
    refine ⟨?_, ?_⟩
    · simp only [dynamic, indirect, List.mem_singleton]
      intro i hi
      exact ⟨addr,h,hi.trans he⟩
    · change check P _ fuel (pc+1) (wr _ (flat W s (rr j)).toInt (flat W s (rr k)))
      rw [he]
      exact ok
  | @seq s v z t u p q a b iha ihb =>
    rw [Cmd.code] at atp
    have hq := atp.right
    rw [Cmd.length] at hq
    rw [Cmd.span, ← Nat.add_assoc]
    exact (iha atp.left).trans (ihb hq)
  | @yes s z t p j q h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Track.jump H atp.left (show (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hp := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp
    have hh := hj.trans (ih hp)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | @no s z t q j p h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Track.pass H atp.left (show ¬ (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hq := atp.right.left
    have he := atp.right.right.left
    simp only [List.length_singleton, Cmd.length] at hq he
    have hh := (hj.trans (ih hq)).trans (Track.jump H he (jump_neg hw h1 z))
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | stop s j p h hn =>
    rw [Cmd.code] at atp
    have hj := Track.pass H atp.left (show ¬ (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hj.trans (Track.jump H atp.right.left (jump_neg hw h1 s))
  | @more s v z t u p j h hn a b iha ihb =>
    have tail := ihb atp
    rw [Cmd.code] at atp
    have hj := Track.jump H atp.left (show (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hp := atp.right.right.left
    have he := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp he
    have hh := (hj.trans (iha hp)).trans (Track.jump H he (jump_neg hw h1 v))
    exact (hh.trans tail).mono (by omega)
  | mono _ h ih => exact (ih atp).mono h

end Close.Meter
