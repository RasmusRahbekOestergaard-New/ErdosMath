import Submission.Close.Slices.Realize

namespace Close.Launch
open Word3.Ram

variable {X Y : Type} {n S : X → ℕ} {xs : X → List ℤ}
    {D : Context Y} {π : Y → Env X}

theorem size_le (emb : Embeds D (context n xs S) π) (y : Y) :
    n (π y).1 ≤ D.n y := by
  rw [emb.n]
  exact Nat.le_add_right _ _

theorem port (emb : Embeds D (context n xs S) π) {i : Y → ℕ} {f : Y → ℤ}
    (num : NatFast D i) (hi : ∀ y, i y < 1+(xs (π y).1).length)
    (value : ∀ y, Port.tape (n (π y).1) (xs (π y).1) (i y) = f y)
    (small : Bound D.n (fun y => (f y).natAbs)) : Fast D f := by
  refine Fast.port num ?_ small
  intro y device m data
  have ready := emb.ready data
  rw [ready.1,ready.2.1]
  exact ⟨hi y,value y⟩

theorem size_read (n : X → ℕ) (xs : X → List ℤ) (S : X → ℕ) :
    NatFast (context n xs S) (fun z => n z.1) := by
  refine port (context n xs S).self (NatFast.const _ 0)
    (fun _ => by omega) (fun _ => rfl) ?_
  refine ⟨1,?_⟩
  intro z
  simp only [Int.natAbs_natCast,pow_one]
  change n z.1 ≤ n z.1+z.2+2
  omega

theorem power_read (n : X → ℕ) (xs : X → List ℤ) (S : X → ℕ) {b : ℕ} (hb : 1 < b)
    (m : X → ℕ) (h : ∀ x, n x = b^m x) :
    Width (context n xs S) (m ∘ Prod.fst) := by
  have e : (fun z : Env X => Nat.log b (n z.1)) = m ∘ Prod.fst :=
    funext fun z => by rw [h,Nat.log_pow hb]; rfl
  rw [← e]
  exact Width.log (size_read n xs S) hb

end Close.Launch
