import Submission.Close.Select.Events

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open BOne.Mixed
namespace Coordinates

variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
    (L : Grid d H E U W)
    (u : Front p d h a) (v : Back p d h b)
variable {D : Type} {F V : D → Type} {J l : ℕ}
    (S : Sheet l J H E U D F V) (T : ℕ)
variable [Fintype D] [Fintype E] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]

def viewSum (d : ℕ) (f : Views d V → Prop) :=
  ∑ t ∈ batches S T d, ∑ v : Family V t, Close.Score.flag (f (pair V t v))

def hitSum (d : ℕ) (f : Tickets d F V → Ax d E → Prop) :=
  ∑ t ∈ batches S T d, ∑ a : Family F t, ∑ v : Family V t, ∑ j : Ax d E, Close.Score.flag (f (word t a v) j)

def distinction (near : Bool) (z : Tickets d F V) :=
  if near then together S z else ¬together S z

def frontY (r : ℕ) := viewSum S T d (B.watch L u S r)
def frontX (near : Bool) (r : ℕ) :=
  hitSum S T d (fun z j => B.towards L u S r z j ∧ distinction S near z)
def tailX (near : Bool) (r : ℕ) :=
  hitSum S T d (fun z j => B.pinned L u v S z j r ∧ distinction S near z)

theorem sum_le {f g : Tickets d F V → Ax d E → Prop} (h : ∀ z j, f z j → g z j) :
    hitSum S T d f ≤ hitSum S T d g := by
  refine sum_le_sum fun t _ => sum_le_sum fun a _ => sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
  by_cases e : f (word t a v) j
  · simp [Close.Score.flag,e,h _ _ e]
  · simp [Close.Score.flag,e]

theorem sum_eq {f g : Tickets d F V → Ax d E → Prop} (h : ∀ z j, f z j ↔ g z j) :
    hitSum S T d f = hitSum S T d g :=
  le_antisymm (sum_le S T (fun z j => (h z j).mp)) (sum_le S T (fun z j => (h z j).mpr))

theorem partition (f : Tickets d F V → Ax d E → Prop) :
    hitSum S T d f =
    hitSum S T d (fun z j => f z j ∧ distinction S true z) +
    hitSum S T d (fun z j => f z j ∧ distinction S false z) := by
  unfold hitSum
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun j _ => ?_
  by_cases h : together S (word t a v) <;> simp [Close.Score.flag,distinction,h]

theorem y_eq (r : ℕ) :
    Y S (B.first L u) B.frontRule (Choose.modes d a r) T = B.frontY L u S T r := by
  unfold Score.Y Score.views frontY viewSum
  exact sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
    flag_congr (B.watch_iff L u S r _)

theorem front_eq (eq : Bool) (r : ℕ) :
    X S (B.first L u) B.frontRule (Choose.modes d a r) T eq =
      B.frontX L u S T true r + (if eq then 0 else B.frontX L u S T false r) := by
  change hitSum S T d (accepted S (B.first L u) B.frontRule (Choose.modes d a r) eq) = _
  unfold frontX
  cases eq
  · rw [if_neg (by decide : ¬false = true),← partition S T (B.towards L u S r)]
    exact sum_eq S T fun z j => by simp [B.towards_iff]
  · rw [if_pos rfl,add_zero]
    exact sum_eq S T fun z j => by simp [B.towards_iff,distinction]

theorem back_eq (eq : Bool) (r : ℕ) :
    X S (B.shifted L u v) B.tailRule (Choose.modes d b r) T eq =
      B.tailX L u v S T true r + (if eq then 0 else B.tailX L u v S T false r) := by
  change hitSum S T d (accepted S (B.shifted L u v) B.tailRule (Choose.modes d b r) eq) = _
  unfold tailX
  cases eq
  · rw [if_neg (by decide : ¬false = true),
      ← partition S T (fun z j => B.pinned L u v S z j r)]
    exact sum_eq S T fun z j => by simp [B.pinned_iff]
  · rw [if_pos rfl,add_zero]
    exact sum_eq S T fun z j => by simp [B.pinned_iff,distinction]

theorem tail_le (near : Bool) (r : ℕ) :
    B.tailX L u v S T near r ≤ B.frontX L u S T near (d*a) :=
  sum_le S T (fun _ _ h => ⟨h.1.1,h.2⟩)

theorem initialY :
    B.frontY L u S T 0 = viewSum S T d (kept S) := by
  unfold frontY viewSum
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    flag_congr ⟨fun h => h.1,fun h => ⟨h,prefix_zero _ _⟩⟩

theorem initialX (near : Bool) :
    B.frontX L u S T near 0 = hitSum S T d (fun z _ =>
      kept S (visible ∘ z) ∧ distinction S near z) := by
  apply sum_eq S T
  intro z j
  exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun h => ⟨⟨⟨h.1,prefix_zero _ _⟩,prefix_zero _ _⟩,h.2⟩⟩

end Coordinates
end Close.Choose
