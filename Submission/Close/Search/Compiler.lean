import Submission.Close.Search.Shared

/-! The native backend takes the five ordinary-rank problems at
independent powers. It includes the padding for the tail frequencies,
all three data axes, the two selectors and the answer array. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Search
open Close.Color Close.Join Close.Score Close.Choose Word3
open Dispatch

variable {P A E U W : Type} {l J p a b h k g c R R₁ R₂ : ℕ} [Fact p.Prime]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {D : Type} {F V : D → Type} [Fintype D] [Nonempty D]
    [∀ t, Fintype (F t)] [∀ t, Fintype (V t)] [∀ t, Nonempty (F t)] [∀ t, Nonempty (V t)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)
    (B : Coordinates p h a b (High l P A) (Ax l E) (Ax l U) (Ax l W))

variable {G O : Type} [AddCommGroup G] [Fintype G] (M : Marking P A E U G O)
variable {X Y : Type} [Fintype X] [Fintype Y]
    (u : Tensor.Transform (Ax l E × Ax l U) X) (v : Tensor.Transform (Ax l W) Y)
    {r r₁ r₂ : ℕ}

def Bases (W Y : Type) [Fintype W] [Fintype Y] [AddCommGroup W]
    (p : ℕ) [Fact p.Prime] (a b g c r r₁ r₂ k : ℕ) :=
  let t := mainBase M l J g c W Y r
  let f := max 2 (max (firstWidth p l J a P A E U) r₁)
  let z := max 2 (max (lastWidth l J b P A E U W) r₂)
  ∀ q, Dispatch.Program S W p a b g k (t^k) (f^k) (z^k) q

include v in
theorem compile_at (e : M.Complete S) (witness : Faithful S)
    (hj : 0 < J) (pos : 0 < c) (hg : 0 < g) (hk : 0 < k)
    (base : 1 < Fintype.card (Site l P A E))
    (t : Exact (core M l J g pos u) k (r^k))
    (f : ScoreAt S B.frontRule r₁ k) (z : ScoreAt S B.tailRule r₂ k) :
    Bases S M W Y p a b g c r r₁ r₂ k := by
  obtain ⟨hr,hb,Q,val⟩ := main_table M l J g pos u v hk t
  exact native S B M e witness hj pos hg val hr hb (score_forms _ _ hk f)
    (score_forms _ _ hk z) (gt base hk)

include v in
theorem compile (e : M.Complete S) (witness : Faithful S)
    (hj : 0 < J) (pos : 0 < c) (hg : 0 < g) (base : 1 < Fintype.card (Site l P A E))
    (t : Short (core M l J g pos u) r)
    (f : Scores S B.frontRule r₁) (z : Scores S B.tailRule r₂) :
    ∃ k, 0 < k ∧ Bases S M W Y p a b g c r r₁ r₂ k := by
  obtain ⟨k,hk,rep,front,back⟩ := (t.period.and (f.period.and z.period)).obtain_one
  exact ⟨k,hk,compile_at S B M u v e witness hj pos hg hk base rep front back⟩

def pairsBase (H E U W : Type) [Fintype H] [Fintype E] [Fintype U] [Fintype W] :=
  Fintype.card (Paint H E U W × Paint H E U W)

include B u v in
theorem concrete (e : M.Complete S) (witness : Faithful S)
    (hj : 0 < J) (pos : 0 < c) (hg : 0 < g) (base : 1 < Fintype.card (Site l P A E)) :
    ∃ k, 0 < k ∧ Bases S M W Y p a b g c (plain M l J g X c)
      (pairsBase (High l P A) (Ax l E) (Ax l U) (Coordinates.Blank p))
      (pairsBase (High l P A) (Ax l E) (Ax l U) (Ax l W)) k :=
  compile S B M u v e witness hj pos hg base (plain_short M l J g pos u)
    (pair_scores _ _) (pair_scores _ _)

end Close.Search
