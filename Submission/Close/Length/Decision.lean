import Submission.Close.Length.List

/-! The scalar returned by the RAM procedure is an integer, which
is tested against zero. A positive summand is equivalent to three
distinct input positions with zero sum, for all n including n < 3. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {H E : Type} [AddCommGroup H] [AddCommGroup E] [Fintype H] [Fintype E]

variable {κ : ℕ}
open Close.Launch

def verdict (p q k : ℕ) [Fact p.Prime] (u : Instance κ) :=
  let d := depth p q k u.n
  Cover.Walk.answer (Digit.code u p q k) (d * full q) (bucket p q d) rounds

theorem correct (hp : Wide p (Digit.power κ)) (hq : 0 < q) (hk : 0 < k) (u : Instance κ) :
    verdict p q k u ≠ 0 ↔ u.verdict := by
  have big := weight_large hp hq (depth_pos (p := p) hq hk u.n)
  have g := Cover.Walk.verdict (Digit.code u p q k) big (contact hp hq hk u.n)
    (cover_start (p := p) hq hk u.n)
  refine g.trans ?_
  change (∃ i j k', Cover.Walk.request (Digit.code u p q k) i j k') ↔
    ∃ i j k', i ≠ j ∧ j ≠ k' ∧ i ≠ k' ∧ u.x i + u.x j + u.x k' = 0
  simp only [Cover.Walk.request,Digit.true_iff u hp hq hk]

namespace Engine
variable (M : Engine p q H E)

def arrays := Cover.visitRoom (retries (M.coefficient+1+3) rounds) (rounds*3)

def capacity (u : Instance κ) := M.arrays * room p q (depth p q M.stride u.n)

def budget (κ n : ℕ) := ticks p q M.stride M.price (Digit.power κ) n

theorem polynomial (κ : ℕ) :
    Bound (Instance.n (k := κ)) M.capacity :=
  (Bound.const _ M.arrays).mul (room_bound Instance.n M.large M.pos)

theorem serve {X : Type} {C : Context X} {n : X → ℕ}
    (hp : Wide p τ) (h : NatFast C n) :
    Service C (extended p q M.price (fun x => depth p q M.stride (n x)))
      (retries (M.coefficient+1+3) rounds) p H E (fun x => depth p q M.stride (n x))
      (fun x => digits τ q (depth p q M.stride (n x))+1) :=
  solve (M.program (read_steps M.large M.pos h)) M.toFormat hp
    (fun _ => depth_pos M.large M.pos _)

theorem execute (hp : Wide p (Digit.power κ)) :
    Paid (context Instance.n Instance.words M.capacity)
      ((M.capacity (κ := κ)) ∘ Prod.fst) (fun z => M.budget κ z.1.n)
      (M := fun _ => 1) (fun z _ => verdict p q M.stride z.1) := by
  let X := Env (Instance κ)
  let n : X → ℕ := fun z => z.1.n
  let C : Context X := context Instance.n Instance.words M.capacity
  let d := fun x => depth p q M.stride (n x)
  let D := extended p q M.price d
  have h : NatFast C n := size_read Instance.n Instance.words M.capacity
  have core := M.serve hp h
  have len := Digit.read_length p M.large M.pos κ h
  have ok : Cover.Room C D p n (fun x => Digit.length p q M.stride κ (n x)+1)
      (fun x => d x*full q) := by
    refine ⟨core.live,h,core.digits,core.depth.right _,?_,fun _ => Nat.succ_pos _,?_⟩
    · intro x
      exact (Nat.le_add_right (n x) 2).trans (input_le M.large M.pos _)
    · intro x
      exact one_extra M.large (depth_pos M.large M.pos _)
  have read := Digit.available M.capacity hp M.large M.pos
  have inc : NatFast C (fun x => bucket p q (d x)) := (core.depth.right _).capacity p
  exact Cover.answer M.site rounds core ok read len inc

end Engine
end Length
end Close.Outer
