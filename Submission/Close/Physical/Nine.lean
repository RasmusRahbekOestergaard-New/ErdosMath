import Submission.Close.Physical.Header
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-! The four plane masks and their affine images. Bit 0 is the least
significant bit, with (x,y) numbered x+3y. The integer frequencies
are the final ones in Move, while the tilt table is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
namespace Nine

inductive Shape
  | one | three | five | six
  deriving DecidableEq

instance : Fintype Shape := ⟨{.one,.three,.five,.six},by intro x; cases x <;> simp⟩

open Shape

def width : Shape → ℕ
  | one => 1 | three => 3 | five => 5 | six => 6

def mask : Shape → ℕ
  | one => 1 | three => 11 | five => 79 | six => 95

def template : Shape → Finset (Fin 9)
  | one => {0}
  | three => {0,1,3}
  | five => {0,1,2,3,6}
  | six => {0,1,2,3,4,6}

theorem bit (s : Shape) (j : Fin 9) :
    j ∈ template s ↔ (mask s).testBit j.val = true := by
  cases s <;> fin_cases j <;> decide

theorem weight (s : Shape) : (template s).card = width s := by cases s <;> decide

def slot : Plane ≃ Fin 9 :=
  (Equiv.prodComm (Fin 3) (Fin 3)).trans (finProdFinEquiv (m := 3) (n := 3))

theorem slot_value (p : Plane) : (slot p).val = p.1.val + 3*p.2.val := rfl

structure Affine where
  perm : Equiv.Perm Plane
  law : ∀ x y, perm (x+y) + perm 0 = perm x + perm y

def Affine.translate (v : Plane) : Affine where
  perm := Equiv.addRight v
  law x y := by
    change x+y+v+(0+v) = x+v+(y+v)
    abel

structure Site where
  kind : Shape
  coord : Affine

def Site.index (z : Site) : Fin 9 ≃ Plane := slot.symm.trans z.coord.perm
def Site.points (z : Site) := (template z.kind).image z.index

theorem Site.card (z : Site) : z.points.card = width z.kind :=
  (card_image_of_injective _ z.index.injective).trans (weight _)

theorem Site.mem (z : Site) (p : Plane) :
    p ∈ z.points ↔ (mask z.kind).testBit (slot (z.coord.perm.symm p)).val = true := by
  rw [← bit]
  change p ∈ (template z.kind).image z.index ↔ z.index.symm p ∈ template z.kind
  constructor
  · intro h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    rwa [Equiv.symm_apply_apply]
  · exact fun h => mem_image.mpr ⟨_,h,z.index.apply_symm_apply p⟩

def sites : Shape → ℕ
  | one => 17925702811
  | three => 162975650194
  | five => 16772276466
  | six => 5410006230

def moment : Shape → ℕ
  | one => 146866070956
  | three => 790634015519
  | five => 49811189433
  | six => 12688724092

def tilt : Shape → List ℕ
  | one => [5000000000,5000000000]
  | three => [1255454176,3744545824,3744545824,1255454176]
  | five => [315724183,1565242989,3119032828,3119032828,1565242989,315724183]
  | six => [158363212,941219170,2341674382,3117486472,2341674382,941219170,158363212]

theorem tilt_size (s : Shape) : (tilt s).length = width s + 1 ∧ (tilt s).sum = 10^10 := by
  cases s <;> decide

theorem totals :
    sites one + sites three + sites five + sites six = 203083635701 ∧
    sites one + 3*sites three + 5*sites five + 6*sites six = 623174073103 ∧
    moment one + moment three + moment five + moment six = 10^12 := by decide

end Nine
end Close.Physical
