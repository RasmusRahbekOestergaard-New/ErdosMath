import Submission.Close.Join.Polynomial
import Submission.Close.Layer.Uniform
import Submission.Word3.ResolveFold

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Displacement
open Word3 Word3.Ram Finset Face.Kernel
open scoped Polynomial

theorem short_linear {Y : Type} {C : Context Y} {N : Y → ℕ} {f : Y → ℤ}
    (a : Linear C N f) (small : Tiny C.n N) : Fast C f := by
  obtain ⟨k,hk⟩ := small.add (Tiny.const _ 1)
  refine ⟨a.word,?_⟩
  intro i hi
  obtain ⟨p⟩ := a.program i hi
  refine ⟨p.code,p.finish,p.large,k+p.clock,p.word,?_⟩
  intro y D m init
  obtain ⟨z,t,r,ht,keep,ok⟩ := p.run init
  exact ⟨z,t,r,ht.trans (times_bound (hk y) le_rfl),keep,ok⟩

theorem short_sum {Y : Type} {C : Context Y} {N : Y → ℕ} {f : (y : Y) → Fin (N y) → ℤ}
    (w : Width C N) (read : Fill.Local C N f) : Fast C (fun y => ∑ i, f y i) :=
  short_linear (Resolve.signed_sum w.read read) w.short.tiny

theorem weight_read {Y : Type} {C : Context Y} {m i : Y → ℕ}
    (a : Width C m) (b : Width C i) : Fast C (fun y => weight (m y) (i y)) :=
  (Signs.sign_read b.read).mul (Signs.choose_read a b)

/-- Induction on a fixed finset produces nested loops. All loop bounds
are logarithmic even when the chosen cutoff decreases along the path. -/
theorem many {A : Type} [DecidableEq A] (s : Finset A) (step : A → ℕ)
    {Y : Type} {C : Context Y} {m : A → Y → ℕ} {t : Y → ℕ}
    (a : ∀ i, Width C (m i)) (b : NatFast C t) :
    Fast C (fun y => cut (t y) (∏ i ∈ s, (1-Polynomial.X^(step i) : ℤ[X])^(m i y))) := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    simp only [prod_empty, constant]
    exact Fast.ite (P := fun y => 0 < t y) ((NatFast.const C 0).lt b)
      (Fast.const C 1) (Fast.const C 0)
  | @insert i s fresh ih =>
    simp only [prod_insert fresh,expand]
    refine short_sum ((a i).add (Width.const C 1)) ?_
    intro Z E π e j hj
    have w := (a i).pull e
    have len : Width E (fun z => (j z).val) :=
      ⟨hj,w.short.of_le (fun z => Nat.le_of_lt_succ (j z).isLt)⟩
    have t' := (e.nat b).sub ((NatFast.const E (step i)).mul hj)
    exact (weight_read w len).mul
      (ih (m := fun d z => m d (π z)) (fun d => (a d).pull e) t')

variable {J : ℕ}

def digit (J : ℕ) (r : Fin (J+1)) := J - r.val

theorem spectrum {I : Type} [Fintype I] (v : I → Fin (J+1)) :
    (∏ i, Q J (v i).val) =
      ∏ a ∈ (univ : Finset (Fin (J+1))).filter (fun a => a.val ≠ 0),
        (1-Polynomial.X^(digit J a) : ℤ[X]) ^ count v a := by
  rw [regroup (fun a : Fin (J+1) => Q J a.val) v, prod_filter]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : a.val = 0 <;> simp [Q,h,digit]

theorem compute {Y : Type} {C : Context Y} {d t : Y → ℕ} {l : ℕ}
    {v : (y : Y) → Balance.Cells (d y) l → Fin (J+1)}
    (w : Width C d) (r : Balance.Read C d v) (b : NatFast C t) :
    Fast C (fun y => K J (t y) (fun i => (v y i).val)) := by
  have a (i : Fin (J+1)) : Width C (fun y => count (v y) i) := by
    refine ⟨Balance.cell_sum w (fun y (j : Balance.Cells (d y) l) =>
      if v y j = i then 1 else 0) ?_,(w.right l).short.of_le ?_⟩
    · intro Z E π e j hj
      exact (r.pull e).at_cell hj (fun z => if z = i then 1 else 0)
    · intro y
      simpa [Balance.Cells] using count_le (v y) i
  simp only [K,spectrum]
  exact many _ (digit J) (m := fun i y => count (v y) i) a b

end Close.Displacement
