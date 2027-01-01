import Submission.Close.Assign.Maps

/-! Explicit perturbations. The ten possible populations embed
in the prime field. Their differences can therefore force any
header difference, even in many coordinates simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

variable {T I P Z A : Type} [Fintype I] [AddCommGroup P] [AddCommGroup Z] [AddCommGroup A]
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) P] {x y : X I} {t u : T}

theorem in_field (hp : 10 ≤ p) {m n : ℕ} (hm : m < 10) (hn : n < 10)
    (h : m ≠ n) : (m : ZMod p) - (n : ZMod p) ≠ 0 := by
  intro e
  have f := congrArg ZMod.val (sub_eq_zero.mp e)
  rw [ZMod.val_natCast_of_lt (hm.trans_le hp),ZMod.val_natCast_of_lt (hn.trans_le hp)] at f
  exact h f

include p in
theorem head_onto (hp : 10 ≤ p) (h : Part.profile x ≠ Part.profile y) (z : P) :
    ∃ w : I → P, header w x - header w y = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ne := in_field hp (population_le x i) (population_le y i) (fun he => hi (Fin.ext he))
  let d : ZMod p := (population x i : ZMod p) - (population y i : ZMod p)
  let v := d⁻¹ • z
  refine ⟨fun j => if j = i then v else 0,?_⟩
  rw [header_single,header_single,← Nat.cast_smul_eq_nsmul (ZMod p),
    ← Nat.cast_smul_eq_nsmul (ZMod p),← sub_smul]
  change d • (d⁻¹ • z) = z
  rw [smul_smul,mul_inv_cancel₀ ne,one_smul]

theorem bit_onto (t : T) (h : x ≠ y) (z : Z) :
    ∃ d : Coeff T I Z, rest d t x - rest d t y = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨fun k => if k = (t,some i) then (if x i then z else -z) else 0,?_⟩
  rw [bump,bump]
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem rest_onto (h : (t,x) ≠ (u,y)) (z : Z) :
    ∃ d : Coeff T I Z, rest d t x - rest d u y = z := by
  by_cases e : t = u
  · subst u
    exact bit_onto t (fun he => h (Prod.ext rfl he)) z
  · exact ⟨fun k => if k = (t,none) then z else 0,by rw [bias,bias,if_pos rfl,if_neg (Ne.symm e),sub_zero]⟩

theorem tagged (h : t ≠ u) (x y : X I) (z : P × Z) :
    ∃ q : Seed T I P Z A, row q t x - row q u y = z := by
  obtain ⟨d,hd⟩ := rest_onto (x := x) (y := y) (t := t) (u := u)
    (fun e => h (congrArg Prod.fst e)) z.2
  refine ⟨(0,fun j => if j = t then z.1 else 0,d,0),Prod.ext ?_ hd⟩
  simp [row,header,h.symm]

include p in
theorem row_onto (hp : 10 ≤ p) (t : T) (h : Part.profile x ≠ Part.profile y) (z : P × Z) :
    ∃ q : Seed T I P Z A, row q t x - row q t y = z := by
  obtain ⟨a,ha⟩ := head_onto hp h z.1
  obtain ⟨d,hd⟩ := bit_onto t (fun e => h (congrArg Part.profile e)) z.2
  refine ⟨(a,0,d,0),Prod.ext ?_ hd⟩
  simpa [row] using ha

theorem tail_onto (t : T) (h : x ≠ y) (z : A) :
    ∃ f : T × X I → A, f (t,x) - f (t,y) = z :=
  ⟨fun j => if j = (t,x) then z else 0,by simp [h.symm]⟩

include p in
theorem col_onto (hp : 10 ≤ p) (t : T) (h : Part.profile x ≠ Part.profile y) (z : P × A) :
    ∃ q : Seed T I P Z A, col q t x - col q t y = z := by
  obtain ⟨a,ha⟩ := head_onto hp h (-z.1)
  obtain ⟨f,hf⟩ := tail_onto t (fun e => h (congrArg Part.profile e)) z.2
  refine ⟨(a,0,0,f),Prod.ext ?_ hf⟩
  change -header a x + 0 - (-header a y + 0) = z.1
  calc
    _ = -(header a x - header a y) := by abel
    _ = _ := by rw [ha,neg_neg]

end Close.Assign
