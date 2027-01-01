import Submission.Close.Search.Compiler
import Submission.Close.Search.Improve

/-! Offline optimization with a finite stopping parameter. Failed
or partial searches never invalidate the produced machine. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Search
open Close.Color Close.Join Close.Score Close.Choose Word3

section ScoreTables
variable {H E U W Z D : Type} {F V : D → Type} {l J k R : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W] [Fintype Z] [Nonempty Z]
    [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    (S : Sheet l J H E U D F V) (P : Rule Z U W)

def scoreBase (steps : ℕ) :=
  max (best (score S P false) (pairsBase H E U W) steps)
    (best (score S P true) (pairsBase H E U W) steps)

theorem tried_scores (steps : ℕ) : Scores S P (scoreBase S P steps) := by
  intro eq
  have z := valid _ (pair_scores S P eq) steps
  cases eq
  · exact z.enlarge (le_max_left _ _)
  · exact z.enlarge (le_max_right _ _)

theorem hits_scores (h : Scores S P R) : ∃ i, ∀ j ≥ i, scoreBase S P j ≤ R := by
  obtain ⟨a,ha⟩ := complete _ (pairsBase H E U W) (h false)
  obtain ⟨b,hb⟩ := complete _ (pairsBase H E U W) (h true)
  exact ⟨max a b,fun j hj => max_le (ha _ ((le_max_left _ _).trans hj))
    (hb _ ((le_max_right _ _).trans hj))⟩

end ScoreTables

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

def coreBase (l J g : ℕ) (pos : 0 < c) (u : Tensor.Transform (Ax l E × Ax l U) X)
    (steps : ℕ) :=
  best (core M l J g pos u) (plain M l J g X c) steps

include v in
theorem optimize (e : M.Complete S) (witness : Faithful S)
    (hj : 0 < J) (pos : 0 < c) (hg : 0 < g) (base : 1 < Fintype.card (Site l P A E))
    (steps : ℕ) :
    ∃ k, 0 < k ∧ Bases S M W Y p a b g c (coreBase M l J g pos u steps)
      (scoreBase S B.frontRule steps) (scoreBase S B.tailRule steps) k :=
  compile S B M u v e witness hj pos hg base
    (valid _ (plain_short M l J g pos u) _) (tried_scores _ _ _) (tried_scores _ _ _)

theorem joint {pos : 0 < c}
    (t : Short (core M l J g pos u) r)
    (f : Scores S B.frontRule r₁) (z : Scores S B.tailRule r₂) :
    ∃ i, ∀ j ≥ i, coreBase M l J g pos u j ≤ r ∧
      scoreBase S B.frontRule j ≤ r₁ ∧ scoreBase S B.tailRule j ≤ r₂ := by
  obtain ⟨a,ha⟩ := complete _ (plain M l J g X c) t
  obtain ⟨b,hb⟩ := hits_scores S B.frontRule f
  obtain ⟨c',hc⟩ := hits_scores S B.tailRule z
  exact ⟨max a (max b c'),fun j hj => ⟨ha j (by omega),hb j (by omega),hc j (by omega)⟩⟩

end Close.Search
