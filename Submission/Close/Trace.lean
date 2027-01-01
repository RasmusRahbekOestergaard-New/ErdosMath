/- Adapted from Boost.CompIR and Boost.CompSim by Tao He (2026).
   SPDX-License-Identifier: Apache-2.0. See NOTICE. -/
import Submission.Boost.CompCode
import Submission.Word3.Machine

/-!
A costed trace for the allocation-free part of the official compiler.
B bounds each arithmetic result and branch argument. H is the exclusive
end of the touched array. Neither parameter occurs in the emitted code.
The heap pointer and the "allocation size" cells are always zero.
-/

namespace Close
open Boost Boost.RAM EndStatement

inductive Trace (B H : ℕ) : Cmd → State → State → ℕ → Prop where
  | skip (s) : Trace B H .skip s s 0
  | one (s : State) (r) (h : 1 ≤ B) : Trace B H (.one r) s (s.put r 1) 1
  | mov (s : State) (r j) (h : (s.reg j).natAbs ≤ B) :
      Trace B H (.mov r j) s (s.put r (s.reg j)) 1
  | size (s : State) (r) (h : (s.mem 0).natAbs ≤ B) (ha : 0 < H) :
      Trace B H (.size r) s (s.put r (s.mem 0)) 1
  | bin (s : State) (op : Arith) (r j k)
      (h : (op.eval (s.reg j) (s.reg k)).natAbs ≤ B) :
      Trace B H (.bin op r j k) s (s.put r (op.eval (s.reg j) (s.reg k))) 1
  | load {s : State} (r j) {a : ℕ} (ha : s.reg j = a) (hb : a < H)
      (h : (s.mem a).natAbs ≤ B) :
      Trace B H (.load r j) s (s.put r (s.mem a)) 1
  | store {s : State} (j k) {a : ℕ} (ha : s.reg j = a) (hb : a < H)
      (h : (s.reg k).natAbs ≤ B) :
      Trace B H (.store j k) s (s.write a (s.reg k)) 1
  | seq {s v u t w p q} (a : Trace B H p s v t) (b : Trace B H q v u w) :
      Trace B H (p ;;ₘ q) s u (t + w)
  | yes {s : State} {u t p} (j q) (h : (s.reg j).natAbs ≤ B) (hn : s.reg j < 0)
      (a : Trace B H p s u t) : Trace B H (.cond j p q) s u (t + 2)
  | no {s : State} {u t q} (j p) (h : (s.reg j).natAbs ≤ B) (hn : ¬ s.reg j < 0)
      (a : Trace B H q s u t) : Trace B H (.cond j p q) s u (t + 2)
  | stop (s : State) (j p) (h : (s.reg j).natAbs ≤ B) (hn : ¬ s.reg j < 0) :
      Trace B H (.loop j p) s s 2
  | more {s : State} {v u t w p} (j) (h : (s.reg j).natAbs ≤ B) (hn : s.reg j < 0)
      (a : Trace B H p s v t) (b : Trace B H (.loop j p) v u w) :
      Trace B H (.loop j p) s u (t + 2 + w)
  | mono {s u p t w} (a : Trace B H p s u t) (h : t ≤ w) : Trace B H p s u w

def flat (W : ℕ) (s : State) := pack 0 W {s with hp := 0}

variable {B H W t u pc : ℕ} {p q : Cmd} {s v z : State} {P : List Instr}

theorem flat_put (W) (s : State) (r x) :
    flat W (s.put r x) = wr (flat W s) (rr r) (BitVec.ofInt W x) :=
  pack_put 0 W {s with hp := 0} r x

theorem flat_write (W) (s : State) (a x) :
    flat W (s.write a x) = wr (flat W s) a (BitVec.ofInt W x) :=
  pack_write 0 W {s with hp := 0} a x

@[simp] theorem flat_reg (W) (s : State) (j) :
    flat W s (rr j) = BitVec.ofInt W (s.reg j) := rfl

@[simp] theorem flat_nat (W) (s : State) (i : ℕ) :
    flat W s i = BitVec.ofInt W (s.mem i) := rfl

theorem read_reg (hw : 0 < W) (hb : B < 2^(W-1)) {j : ℕ} (h : (s.reg j).natAbs ≤ B) :
    (flat W s (rr j)).toInt = s.reg j := signed hw (h.trans_lt hb)

theorem jump_neg (hw : 0 < W) (hone : 1 < (2:ℕ)^(W-1)) (s : State) :
    (flat W s (-1)).toInt < 0 := by
  change (BitVec.ofInt W (-1)).toInt < 0
  rw [signed (x := -1) hw (by simpa using hone)]
  decide

/-- Every positive address used in a load/store is below H. For fixed
source code all negative register addresses are fixed in the program. -/
theorem Trace.sim (a : Trace B H p s z t) (hw : 0 < W) (hb : B < 2^(W-1))
    (hone : 1 ≤ B) (hsp : H ≤ B) (atp : At P pc (p.code pc)) :
    Steps P pc (flat W s) (pc + p.span) (flat W z) t := by
  have h1 := hone.trans_lt hb
  induction a generalizing pc with
  | skip => exact Steps.refl _ _ _
  | one s r _ =>
    apply Steps.one
    intro fuel
    rw [exec, atp.get, flat_put]
    rfl
  | mov s r j _ =>
    apply Steps.one
    intro fuel
    rw [exec, atp.get, flat_put]
    change exec P fuel (pc+1) (wr _ _ (_ + 0#W)) = _
    rw [BitVec.add_zero]
    rfl
  | size s r _ _ =>
    apply Steps.one
    intro fuel
    rw [exec, atp.get, flat_put]
    change exec P fuel (pc+1) (wr _ _ (flat W s (0#W).toInt)) = _
    rw [BitVec.toInt_zero]
    rfl
  | bin s op r j k _ =>
    apply Steps.one
    intro fuel
    cases op <;> rw [exec, atp.get, flat_put] <;>
      simp only [Arith.eval, BitVec.ofInt_add, of_sub, BitVec.ofInt_mul] <;> rfl
  | @load s r j addr ha h _ =>
    have he : (flat W s (rr j)).toInt = addr := by
      rw [flat_reg, ha, signed hw (by omega)]
    apply Steps.one
    intro fuel
    rw [exec, atp.get, flat_put]
    simp only [he]
    rfl
  | @store s j k addr ha h _ =>
    have he : (flat W s (rr j)).toInt = addr := by
      rw [flat_reg, ha, signed hw (by omega)]
    apply Steps.one
    intro fuel
    rw [exec, atp.get, flat_write]
    simp only [he]
    rfl
  | @seq s v z t u p q a b iha ihb =>
    rw [Cmd.code] at atp
    have hq := atp.right
    rw [Cmd.length] at hq
    rw [Cmd.span, ← Nat.add_assoc]
    exact (iha atp.left).trans (ihb hq)
  | @yes s z t p j q h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Steps.jump atp.left (show (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hp := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp
    have hh := hj.trans (ih hp)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | @no s z t q j p h hn a ih =>
    rw [Cmd.code] at atp
    have hj := Steps.pass atp.left (show ¬ (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hq := atp.right.left
    have he := atp.right.right.left
    simp only [List.length_singleton, Cmd.length] at hq he
    have hh := (hj.trans (ih hq)).trans (Steps.jump he (jump_neg hw h1 z))
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hh.mono (by omega)
  | stop s j p h hn =>
    rw [Cmd.code] at atp
    have hj := Steps.pass atp.left (show ¬ (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    rw [Cmd.span, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hj.trans (Steps.jump atp.right.left (jump_neg hw h1 s))
  | @more s v z t u p j h hn a b iha ihb =>
    have tail := ihb atp
    rw [Cmd.code] at atp
    have hj := Steps.jump atp.left (show (flat W s (rr j)).toInt < 0 by
      rw [read_reg hw hb h]
      exact hn)
    have hp := atp.right.right.left
    have he := atp.right.right.right
    simp only [List.length_singleton, Cmd.length] at hp he
    have hh := (hj.trans (iha hp)).trans (Steps.jump he (jump_neg hw h1 v))
    exact (hh.trans tail).mono (by omega)
  | mono _ h ih => exact (ih atp).mono h

end Close
