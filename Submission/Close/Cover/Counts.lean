import Submission.Close.Cover.Collision

/-! Subtract a refined histogram from the coarse one. At any index
the difference counts all partners having a different digit at
the extra slot. Streaming over slots gives the weighted collision
measure without constructing a quadratic list. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover
open FilterRows

variable {p n s b : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p s) (r : Plan p s b) (j : ℕ)

def population (z : Fin n → Dig p b) (i : Fin n) :=
  bins (addr ∘ z) (fun _ => 1) (addr (z i))

theorem population_eq (z : Fin n → Dig p b) (i : Fin n) :
    population z i = ∑ k, if z i = z k then 1 else 0 := by
  simp only [population,bins,Function.comp_apply,addr_eq]

def more (t : Fin s) (i : Fin n) : Dig p (b+1) :=
  Fin.append (place x r j i) (fun _ : Fin 1 => x i t)

theorem more_eq (t : Fin s) (i k : Fin n) :
    more x r j t i = more x r j t k ↔ place x r j i = place x r j k ∧ x i t = x k t := by
  constructor
  · intro h
    constructor
    · exact funext fun a => by simpa only [more,Fin.append_left] using congrFun h (a.castAdd 1)
    · simpa only [more,Fin.append_right] using congrFun h (Fin.natAdd b (0:Fin 1))
  · rintro ⟨a,c⟩
    simp only [more,a,c]

def delta (t : Fin s) (i : Fin n) : ℤ :=
  (population (place x r j) i:ℤ) - population (more x r j t) i

theorem delta_eq (t : Fin s) (i : Fin n) :
    delta x r j t i =
      ∑ k, (atom r j (x i-x k) (if (x i-x k) t = 0 then 0 else 1) : ℤ) := by
  rw [delta,population_eq,population_eq,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [more_eq]
  have h : project r j (x i - x k) = 0 ↔ place x r j i = place x r j k := by
    rw [map_sub,sub_eq_zero]; rfl
  by_cases a : place x r j i = place x r j k <;> by_cases v : x i t = x k t <;>
    simp only [atom,h,Pi.sub_apply,sub_eq_zero] <;> simp [a,v]

theorem total_eq (i : Fin n) : ∑ t, delta x r j t i = (error x r j i:ℤ) := by
  simp_rw [delta_eq]
  rw [sum_comm,error,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : project r j (x i-x k) = 0 <;> simp [atom,h,Ink.distance]


variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {D : Charge X} {N M S L : X → ℕ} {K : ℕ}

variable {z : (x : X) → Fin (N x) → Dig p (M x)}

theorem census (h : Live C D) (n : NatFast C N) (m : Width C M)
    (hn : ∀ x, N x ≤ D.room x) (hm : ∀ x, p^M x ≤ D.room x)
    (u : Digit.Available C M N p z) :
    Pay C D (1+1) (M := N) (fun x i => (population (z x) i : ℤ)) := by
  have a := route h n m hn hm u (w := fun _ _ => 1) (fun _ _ _ => NatFast.const _ 1)
  refine a.map h n hn ?_
  intro Y E π e read U A ρ g i hi
  exact read g (fun y => addr (z (π (ρ y)) (i y)))
    (read_addr (m.pull (e.chain g)) (u (e.chain g) i hi))

end Cover
end Close.Outer
