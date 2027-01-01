import Submission.Close.Select.Dispatch

/-! Factor every initial score into a sum of products of local
physical counts. The rank and the number of input colors never enter
these local counts. Hit counts include all low indices. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed

theorem all_flags {I : Type} [Fintype I] (p : I → Prop) :
    Score.flag (∀ i, p i) = ∏ i, Score.flag (p i) := by
  apply Int.ofNat_inj.mp
  simpa only [Nat.cast_prod] using (Score.flags p).symm

theorem options {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    (p : ∀ i, I i → Prop) :
    (∑ v : ∀ i, I i, Score.flag (∀ i, p i (v i))) = ∏ i, ∑ x, Score.flag (p i x) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => all_flags _

theorem choices {n : ℕ} {I K : Fin n → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (K i)]
    (p : ∀ i, I i → K i → Prop) :
    (∑ a : ∀ i, I i, ∑ v : ∀ i, K i, Score.flag (∀ i, p i (a i) (v i))) =
    ∏ i, ∑ x, ∑ y, Score.flag (p i x y) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun a _ => options (fun i => p i (a i))

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (S : Sheet l J H E U D F V)

def visits (t : D) := ∑ v : V t, Score.flag (S.keep ⟨t,v⟩ = true)

def test (same : Bool) (t : D) (a : F t) (v : V t) :=
  S.keep ⟨t,v⟩ = true ∧ (same = true →
    (S.src ⟨t,a,v⟩).1.1 = (S.dst ⟨t,a,v⟩).1.1)

def hits (same : Bool) (t : D) :=
  ∑ a : F t, ∑ v : V t, Score.flag (test S same t a v)

def volume (w : D → ℕ) (T d : ℕ) :=
  ∑ t ∈ batches S T d, ∏ i, w (t i)

theorem common (z : Coordinates.Tickets d F V) :
    Coordinates.together S z ↔ ∀ i, (S.src (z i)).1.1 = (S.dst (z i)).1.1 := by
  change ((fun i => (S.src (z i)).1.1.1),(fun i => (S.src (z i)).1.1.2)) =
    ((fun i => (S.dst (z i)).1.1.1),(fun i => (S.dst (z i)).1.1.2)) ↔ _
  simp only [Prod.ext_iff,funext_iff,forall_and]

theorem selection (t : Ax d D) (a : Family F t) (v : Family V t) (same : Bool) :
    (Coordinates.kept S (visible ∘ word t a v) ∧
      (same = true → Coordinates.together S (word t a v))) ↔
    ∀ i, test S same (t i) (a i) (v i) := by
  rw [common]
  cases same <;> simp only [Coordinates.kept,Function.comp_apply,visible,word,test,
    Bool.false_eq_true,false_implies,and_true,true_implies,forall_and]

theorem initialY (T d : ℕ) :
    Coordinates.initialViews S T d = volume S (visits S) T d := by
  unfold Coordinates.initialViews Coordinates.viewSum volume
  exact sum_congr rfl fun t _ =>
    options (I := fun i => V (t i)) (fun i v => S.keep ⟨t i,v⟩ = true)

def initial (same : Bool) (T d : ℕ) :=
  Coordinates.hitSum S T d (fun z _ => Coordinates.kept S (visible ∘ z) ∧
    (same = true → Coordinates.together S z))

theorem initial_formula (same : Bool) (T d : ℕ) :
    initial S same T d = volume S (hits S same) T d * Fintype.card E ^ d := by
  unfold initial Coordinates.hitSum volume
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have e := choices (I := fun i => F (t i)) (K := fun i => V (t i))
    (fun i => test S same (t i))
  unfold hits
  rw [← e]
  simp only [sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  unfold Ax; rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    flag_congr (selection S t a v same),mul_comm,Nat.cast_id]

theorem initial_near (T d : ℕ) :
    Coordinates.initialHits S T d true = volume S (hits S true) T d * Fintype.card E ^ d := by
  rw [← initial_formula]
  unfold Coordinates.initialHits initial
  apply Coordinates.sum_eq
  intro z j
  simp [Coordinates.distinction]

theorem initial_cross (T d : ℕ) :
    Coordinates.initialHits S T d false ≤ volume S (hits S false) T d * Fintype.card E ^ d := by
  rw [← initial_formula]
  unfold Coordinates.initialHits initial
  apply Coordinates.sum_le
  intro z j h
  exact ⟨h.1,fun e => (Bool.false_ne_true e).elim⟩

end Close.Count
