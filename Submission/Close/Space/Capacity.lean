import Submission.Close.Space.Masks
import Submission.Close.Slices.Time

/-! Separate the exponential part of the directory size from its
quadratic-in-depth factor. No covering, distribution or rank bound
is used to bound simultaneous occupancy. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Finset
open Close.Color.Layout

variable (P A E U W : Type) [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]

def positions := Fintype.card P * Fintype.card A * Fintype.card E

theorem site_size (l : ℕ) :
    Fintype.card (Color.Site l P A E) = positions P A E ^ l := by
  simp only [Color.Site,High,Ax,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    positions,mul_pow]

theorem address_size (l : ℕ) :
    Fintype.card (Address l P A E) =
      (positions P A E * (Fintype.card P * Fintype.card A))^l := by
  simp only [Address,High,Ax,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    positions,mul_pow]

theorem source_size (l : ℕ) :
    Fintype.card (Source l P A E U W) =
      (positions P A E * (Fintype.card U * Fintype.card W))^l := by
  simp only [Source,Letter,High,Ax,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    positions,mul_pow,mul_assoc]

theorem banks {r : ℕ} (h : Fintype.card P * Fintype.card A ≤ r)
    (e : Fintype.card U * Fintype.card W ≤ r) (l : ℕ) :
    bank l P A E U W ≤ (positions P A E * r)^l := by
  unfold bank
  rw [source_size,address_size]
  exact max_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ e) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _)

variable {D : Type} [Fintype D] (F : D → Type) [∀ t, Fintype (F t)]

abbrev Strips (l : ℕ) (F : D → Type) (t : Ax l D) := Frame.Axis F t

theorem strip {r : ℕ} (h : ∀ t, Fintype.card (F t) ≤ r) {l : ℕ} (t : Ax l D) :
    Fintype.card (Strips l F t) ≤ r^l := by
  change Fintype.card ((i : Fin l) → F (t i)) ≤ _
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : Fin l, r := prod_le_prod' fun i _ => h _
    _ = _ := by simp

theorem rows {r : ℕ} (h : ∀ t, Fintype.card (F t) ≤ r) (l : ℕ) :
    rowBase (High l P A) (Ax l E) (Strips l F) ≤ (positions P A E * r)^l := by
  change ((univ : Finset (Ax l D)).sup fun t => Fintype.card (Strips l F t)) *
    Fintype.card (Color.Site l P A E) ≤ _
  rw [site_size,mul_pow,mul_comm _ (positions P A E ^ l)]
  exact Nat.mul_le_mul_left _ (Finset.sup_le (fun i _ => strip F h i))

def slope (l : ℕ) := stride (High l P A) (Ax l E) (Ax l U) (Ax l W) (Strips l F)

def peak (l r d : ℕ) := (positions P A E * r)^(l*d)

def poly (u k n : ℕ) := 23 + n + n*(u*k+1)*(2+12*(u*k))

theorem spool {r : ℕ} (h : Fintype.card P * Fintype.card A ≤ r)
    (f : ∀ t, Fintype.card (F t) ≤ r) (l d : ℕ) :
    Marking.spool l P A E U W (Strips l F) d ≤
      poly (slope P A E U W F l) d (peak P A E l r d) := by
  have a : Address.count l P A E d ≤ peak P A E l r d := by
    rw [Address.count,address_size,peak,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _) _
  have b : rowBase (High l P A) (Ax l E) (Strips l F)^d ≤ peak P A E l r d := by
    rw [peak,pow_mul]
    exact Nat.pow_le_pow_left (rows P A E F f _) _
  unfold Marking.spool reserve poly
  dsimp only
  rw [add_left_comm,← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_left a _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b))

theorem storage {r : ℕ} (h : Fintype.card P * Fintype.card A ≤ r)
    (e : Fintype.card U * Fintype.card W ≤ r) (f : ∀ t, Fintype.card (F t) ≤ r)
    (l k m R : ℕ) :
    Marking.storage l P A E U W (Strips l F) R k m ≤
      20*R*peak P A E l r (m*k) + poly (slope P A E U W F l) (m*k) (peak P A E l r (m*k)) := by
  apply max_le
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Layout.memory peak
    rw [pow_mul _ l (m*k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (banks P A E U W h e l) _)
  · exact (spool P A E U W F h f _ _).trans (Nat.le_add_left ..)

end Close.Space
