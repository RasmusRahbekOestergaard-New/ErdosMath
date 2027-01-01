import Submission.Close.Count.Mass

/-! Each term is a rounded integer computed from fixed finite arrays.
The six costs are scanning the batch names, building the left lists,
scanning the views, expanding the selected views and the two sorts of
matches. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed

def up (n d : ℕ) := if n = 0 then 0 else (n-1)/d+1

theorem up_le {n d B : ℕ} (hd : 0 < d) : up n d ≤ B ↔ n ≤ B*d := by
  by_cases hn : n = 0
  · simp [up,hn]
  rw [up,if_neg hn,Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul hd]
  omega

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (S : Sheet l J H E U D F V)

def estimate (p a b g y : ℕ) :=
  max (Fintype.card D)
  (max (up (mass S (missingCount F) y * Fintype.card (H × E)) (y^g))
  (max (up (mass S (missingCount V) y) (y^g))
  (max (up (mass S (visits S) y * (Fintype.card E * 6^a)) (p^a*y^g))
  (max (up (mass S (hits S true) y * (Fintype.card E * 6^a)) (p^a*y^g))
       (up (mass S (hits S false) y * (Fintype.card E * 6^a * 2^b))
         ((p^2)^a*p^b*y^g))))))

structure Expenses (p a b g y B : ℕ) : Prop where
  directory : Fintype.card D ≤ B
  build : mass S (missingCount F) y * Fintype.card (H × E) ≤ B * 1 * y^g
  read : mass S (missingCount V) y * 1 ≤ B * 1 * y^g
  expand : mass S (visits S) y * (Fintype.card E * 6^a) ≤ B * p^a * y^g
  same : mass S (hits S true) y * (Fintype.card E * 6^a) ≤ B * p^a * y^g
  cross : mass S (hits S false) y * (Fintype.card E * 6^a * 2^b) ≤
    B * ((p^2)^a * p^b) * y^g

variable {p a b g y B : ℕ}

omit [Fintype U] in
theorem expenses_iff (hp : 0 < p) (hy : 0 < y) :
    Expenses S p a b g y B ↔ estimate S p a b g y ≤ B := by
  have h : 0 < y^g := pow_pos hy _
  have e : 0 < p^a*y^g := Nat.mul_pos (pow_pos hp _) h
  have f : 0 < (p^2)^a*p^b*y^g :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (pow_pos hp _) _) (pow_pos hp _)) h
  simp only [estimate,max_le_iff,up_le h,up_le e,up_le f]
  rw [← mul_assoc B (p^a) (y^g),← mul_assoc B ((p^2)^a*p^b) (y^g)]
  constructor
  · intro z
    exact ⟨z.directory,by simpa only [mul_one] using z.build,by simpa only [mul_one] using z.read,
      z.expand,z.same,by simpa only [← mul_assoc] using z.cross⟩
  · rintro ⟨d,c,r,x,s,q⟩
    exact ⟨d,by simpa only [mul_one] using c,by simpa only [mul_one] using r,
      x,s,by simpa only [← mul_assoc] using q⟩

theorem priced (hp : 0 < p) (hy : 0 < y) (a b g : ℕ) :
    Expenses S p a b g y (estimate S p a b g y) :=
  (expenses_iff S hp hy).mpr le_rfl

end Close.Count
