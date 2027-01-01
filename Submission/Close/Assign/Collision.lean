import Submission.Close.Assign.Reach

/-! Bound a pair's collision probability using only the coordinates
that distinguish it. The last lemma counts incidental hits on
arbitrary words, including rejected words. -/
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
variable [Fintype T] [Fintype P] [Fintype Z] [Fintype A]

def pairCost {D R : Type} [Fintype D] (f : D → R) (g : D → R) :=
  avg univ fun d => ind (f d = g d)

theorem pair_value {D Y : Type} [AddCommGroup D] [AddCommGroup Y] [Fintype D] [Fintype Y]
    (f g : D → Y) (hf : ∀ a b, f (a+b) = f a + f b)
    (hg : ∀ a b, g (a+b) = g a + g b)
    (onto : ∀ z, ∃ a, f a - g a = z) : pairCost f g = 1 / num Y := by
  apply balanced
  apply uniform_add
  intro z
  obtain ⟨a,rfl⟩ := onto z
  exact ⟨a,fun b => by rw [hf,hg]; abel⟩

theorem other (h : t ≠ u) (x y : X I) :
    pairCost (fun q : Seed T I P Z A => row q t x) (fun q => row q u y) = 1 / num (P × Z) :=
  pair_value _ _ (fun a b => row_add a b t x) (fun a b => row_add a b u y) (tagged h x y)

theorem projected {V : Type} [AddCommGroup V] [Fintype V] (f : Z →+ V)
    (sur : Function.Surjective f) (h : (t,x) ≠ (u,y)) :
    pairCost (fun q : Seed T I P Z A => f (row q t x).2) (fun q => f (row q u y).2) =
      1 / num V := by
  refine pair_value _ _ ?_ ?_ ?_
  · intro a b
    rw [row_add,Prod.snd_add,map_add]
  · intro a b
    rw [row_add,Prod.snd_add,map_add]
  · intro z
    obtain ⟨w,rfl⟩ := sur z
    obtain ⟨d,hd⟩ := rest_onto h w
    refine ⟨(0,0,d,0),?_⟩
    rw [← map_sub]
    exact congrArg f hd

theorem along (t : T) (h : x ≠ y) :
    pairCost (fun q : Seed T I P Z A => row q t x) (fun q => row q t y) ≤ 1 / num Z := by
  have he := projected (P := P) (A := A) (AddMonoidHom.id Z) Function.surjective_id
    (show (t,x) ≠ (t,y) from fun e => h (congrArg Prod.snd e))
  rw [← he]
  exact mono fun _ _ => imply fun e => congrArg Prod.snd e

theorem column (t : T) (h : x ≠ y) :
    pairCost (fun q : Seed T I P Z A => col q t x) (fun q => col q t y) ≤ 1 / num A := by
  let f := fun (q : Seed T I P Z A) => (col q t x).2
  let g := fun (q : Seed T I P Z A) => (col q t y).2
  have e : pairCost f g = 1 / num A := by
    refine pair_value _ _ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro z
    obtain ⟨c,hc⟩ := tail_onto t h z
    exact ⟨(0,0,0,c),hc⟩
  rw [← e]
  exact mono fun _ _ => imply fun eq => congrArg Prod.snd eq

include p in
theorem row_full (hp : 10 ≤ p) (t : T) (h : Part.profile x ≠ Part.profile y) :
    pairCost (fun q : Seed T I P Z A => row q t x) (fun q => row q t y) = 1 / num (P × Z) :=
  pair_value _ _ (fun a b => row_add a b t x) (fun a b => row_add a b t y) (row_onto hp t h)

include p in
theorem col_full (hp : 10 ≤ p) (t : T) (h : Part.profile x ≠ Part.profile y) :
    pairCost (fun q : Seed T I P Z A => col q t x) (fun q => col q t y) = 1 / num (P × A) :=
  pair_value _ _ (fun a b => col_add a b t x) (fun a b => col_add a b t y) (col_onto hp t h)

end Close.Assign
