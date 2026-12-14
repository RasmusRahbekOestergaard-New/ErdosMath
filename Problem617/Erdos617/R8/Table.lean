import Erdos617.R8.Defs

/-!
# Erdős Problem 617, r = 8: recursive edge floors

A floor table is a list indexed by the number of vertices `m`: `none` says that no vertex set of
the family has `m` vertices, `some b` says that every such set spans at least `b` doubled edges.
`step_sound` proves one row from the previous one by deleting the closed neighbourhood of a
minimum-degree vertex; the concrete rows are checked by `decide`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The claim an entry makes about a doubled edge count. -/
def Ok : Option ℕ → ℕ → Prop
  | none, _ => False
  | some b, p => b ≤ p

variable (G) in
/-- A table holds for a family of vertex sets. -/
def Holds (Fam : Finset V → Prop) (t : List (Option ℕ)) : Prop :=
  ∀ W, Fam W → Ok (t.getD W.card (some 0)) (P G W)

/-- The minimum of a list, `none` for the empty list. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | x :: xs => some (match minOpt xs with
      | none => x
      | some y => min x y)

lemma minOpt_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) : ∃ y, minOpt l = some y ∧ y ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨_, rfl, ?_⟩
      cases minOpt l <;> simp
    · obtain ⟨y, hy, hyx⟩ := ih hx
      refine ⟨_, rfl, ?_⟩
      rw [hy]; simp; omega

/-- The value of the deletion step at `m` vertices. -/
def stepVal (g : ℕ → ℕ) (prev : List (Option ℕ)) (m : ℕ) : Option ℕ :=
  if m = 0 then some 0 else
    minOpt ((List.range m).filterMap (fun d =>
      (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))))

/-- The entry-wise check of a row against the previous row. -/
def rowCheck (g : ℕ → ℕ) (prev cur : List (Option ℕ)) (emptyAt : ℕ → Bool) : Bool :=
  decide (cur.length ≤ 66) && (List.range 66).all fun m =>
    match cur.getD m (some 0) with
    | none => emptyAt m || (stepVal g prev m).isNone
    | some c => match stepVal g prev m with
      | none => true
      | some v => decide (c ≤ v)

lemma ok_mono {o : Option ℕ} {p q : ℕ} (h : Ok o p) (hpq : p ≤ q) : Ok o q := by
  cases o with
  | none => exact h
  | some b => exact le_trans h hpq

/-- The value of the step bounds `P W` from below. -/
lemma stepVal_bound {g : ℕ → ℕ} {prev : List (Option ℕ)} (FamP FamC : Finset V → Prop)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    {W : Finset V} (hW : FamC W) :
    ∃ v, stepVal g prev W.card = some v ∧ v ≤ P G W := by
  by_cases h0 : W.card = 0
  · exact ⟨0, by simp [stepVal, h0], Nat.zero_le _⟩
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := exists_mindeg (G := G) hne
  have hsplit := card_split (G := G) hx
  have hU := hprev _ (hnn W hW x hx hmin)
  have hUc : (nn G x W).card = W.card - 1 - dg G x W := by omega
  rw [hUc] at hU
  have hacc' := hacc W hW x hx hmin
  have hmd := mindeg_le (G := G) hx hmin
  have hev := P_even (G := G) W
  cases hb : prev.getD (W.card - 1 - dg G x W) (some 0) with
  | none => rw [hb] at hU; exact hU.elim
  | some b =>
    rw [hb] at hU
    have hU' : b ≤ P G (nn G x W) := hU
    set m := W.card
    set d := dg G x W
    have hmem : max (b + g d) (m * d + m * d % 2) ∈ (List.range m).filterMap (fun d =>
        (prev.getD (m - 1 - d) (some 0)).map (fun b => max (b + g d) (m * d + m * d % 2))) := by
      rw [List.mem_filterMap]
      exact ⟨d, List.mem_range.mpr (by omega), by rw [hb]; rfl⟩
    obtain ⟨y, hy, hyle⟩ := minOpt_le hmem
    refine ⟨y, by unfold stepVal; rw [if_neg h0]; exact hy, le_trans hyle ?_⟩
    have h2 : m * d + m * d % 2 ≤ P G W := by
      obtain ⟨k, hk⟩ := hev
      omega
    exact max_le (by omega) h2

/-- Soundness of a checked row. -/
theorem step_sound {g : ℕ → ℕ} {prev cur : List (Option ℕ)} {emptyAt : ℕ → Bool}
    (FamP FamC : Finset V → Prop) (hcheck : rowCheck g prev cur emptyAt = true)
    (hprev : Holds G FamP prev)
    (hnn : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) → FamP (nn G x W))
    (hacc : ∀ W, FamC W → ∀ x ∈ W, (∀ y ∈ W, dg G x W ≤ dg G y W) →
      P G (nn G x W) + g (dg G x W) ≤ P G W)
    (hempty : ∀ W, FamC W → emptyAt W.card = true → False) :
    Holds G FamC cur := by
  intro W hW
  unfold rowCheck at hcheck
  rw [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hlen, hcheck⟩ := hcheck
  obtain ⟨v, hv, hvP⟩ := stepVal_bound FamP FamC hprev hnn hacc hW
  by_cases hm : W.card < 66
  · have hc := List.all_eq_true.mp hcheck W.card (List.mem_range.mpr hm)
    cases hcur : cur.getD W.card (some 0) with
    | none =>
      rw [hcur] at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with he | hn
      · exact (hempty W hW he).elim
      · rw [hv] at hn; simp at hn
    | some c =>
      rw [hcur, hv] at hc
      simp only [decide_eq_true_eq] at hc
      exact le_trans hc hvP
  · have : cur.getD W.card (some 0) = some 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [this]; exact Nat.zero_le _

def row0 : List (Option ℕ) := [some 0, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 106, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 148, some 182, some 212, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 190, some 210, some 240, some 268, some 298, some 320, some 350, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def row5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 232, some 252, some 268, some 298, some 326, some 354, some 378, some 406, some 428, some 453, some 483, some 518, some 576, some 638, some 700, some 766, some 832, some 902, some 972, some 1046, some 1120, some 1198, some 1276, some 1358, some 1440, some 1526, some 1612, some 1702, some 1792, some 1886]

def row6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 274, some 294, some 310, some 326, some 356, some 384, some 412, some 436, some 462, some 486, some 511, some 536, some 561, some 586, some 616, some 643, some 678, some 720, some 765, some 806, some 859, some 896, some 956]

def row7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 316, some 336, some 352, some 368, some 384, some 414, some 442, some 470, some 494, some 520, some 544, some 569, some 594, some 619, some 644, some 669]

def row3gen : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 148, some 164, some 192, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def trow1 : List (Option ℕ) := [some 0, some 0, some 2, some 6, some 12, some 20, some 30, some 42, some 56, some 72, some 90, some 110, some 132, some 156, some 182, some 210, some 240, some 272, some 306, some 342, some 380, some 420, some 462, some 506, some 552, some 600, some 650, some 702, some 756, some 812, some 870, some 930, some 992, some 1056, some 1122, some 1190, some 1260, some 1332, some 1406, some 1482, some 1560, some 1640, some 1722, some 1806, some 1892, some 1980, some 2070, some 2162, some 2256, some 2352, some 2450, some 2550, some 2652, some 2756, some 2862, some 2970, some 3080, some 3192, some 3306, some 3422, some 3540, some 3660, some 3782, some 3906, some 4032, some 4160]

def trow2 : List (Option ℕ) := [some 0, some 0, some 0, some 2, some 4, some 8, some 12, some 18, some 24, some 32, some 40, some 50, some 60, some 72, some 84, some 98, some 112, some 128, some 144, some 162, some 180, some 200, some 220, some 242, some 264, some 288, some 312, some 338, some 364, some 392, some 420, some 450, some 480, some 512, some 544, some 578, some 612, some 648, some 684, some 722, some 760, some 800, some 840, some 882, some 924, some 968, some 1012, some 1058, some 1104, some 1152, some 1200, some 1250, some 1300, some 1352, some 1404, some 1458, some 1512, some 1568, some 1624, some 1682, some 1740, some 1800, some 1860, some 1922, some 1984, some 2048]

def trow3 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 10, some 14, some 18, some 24, some 30, some 36, some 44, some 52, some 60, some 70, some 80, some 90, some 102, some 114, some 126, some 140, some 154, some 168, some 184, some 200, some 216, some 234, some 252, some 270, some 290, some 310, some 330, some 352, some 374, some 396, some 420, some 444, some 468, some 494, some 520, some 546, some 574, some 602, some 630, some 660, some 690, some 720, some 752, some 784, some 816, some 850, some 884, some 918, some 954, some 990, some 1026, some 1064, some 1102, some 1140, some 1180, some 1220, some 1260, some 1302, some 1344]

def trow4 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 12, some 16, some 20, some 24, some 30, some 36, some 42, some 48, some 56, some 64, some 72, some 80, some 90, some 100, some 110, some 120, some 132, some 144, some 156, some 168, some 182, some 196, some 210, some 224, some 240, some 256, some 272, some 288, some 306, some 324, some 342, some 360, some 380, some 400, some 420, some 440, some 462, some 484, some 506, some 528, some 552, some 576, some 600, some 624, some 650, some 676, some 702, some 728, some 756, some 784, some 812, some 840, some 870, some 900, some 930, some 960, some 992]

def trow5 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 14, some 18, some 22, some 26, some 30, some 36, some 42, some 48, some 54, some 60, some 68, some 76, some 84, some 92, some 100, some 110, some 120, some 130, some 140, some 150, some 162, some 174, some 186, some 198, some 210, some 224, some 238, some 252, some 266, some 280, some 296, some 312, some 328, some 344, some 360, some 378, some 396, some 414, some 432, some 450, some 470, some 490, some 510, some 530, some 550, some 572, some 594, some 616, some 638, some 660, some 684, some 708, some 732, some 756, some 780]

def trow6 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 16, some 20, some 24, some 28, some 32, some 36, some 42, some 48, some 54, some 60, some 66, some 72, some 80, some 88, some 96, some 104, some 112, some 120, some 130, some 140, some 150, some 160, some 170, some 180, some 192, some 204, some 216, some 228, some 240, some 252, some 266, some 280, some 294, some 308, some 322, some 336, some 352, some 368, some 384, some 400, some 416, some 432, some 450, some 468, some 486, some 504, some 522, some 540, some 560, some 580, some 600, some 620, some 640]

def trow7 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 18, some 22, some 26, some 30, some 34, some 38, some 42, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 92, some 100, some 108, some 116, some 124, some 132, some 140, some 150, some 160, some 170, some 180, some 190, some 200, some 210, some 222, some 234, some 246, some 258, some 270, some 282, some 294, some 308, some 322, some 336, some 350, some 364, some 378, some 392, some 408, some 424, some 440, some 456, some 472, some 488, some 504, some 522, some 540]

def trow8 : List (Option ℕ) := [some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 0, some 2, some 4, some 6, some 8, some 10, some 12, some 14, some 16, some 20, some 24, some 28, some 32, some 36, some 40, some 44, some 48, some 54, some 60, some 66, some 72, some 78, some 84, some 90, some 96, some 104, some 112, some 120, some 128, some 136, some 144, some 152, some 160, some 170, some 180, some 190, some 200, some 210, some 220, some 230, some 240, some 252, some 264, some 276, some 288, some 300, some 312, some 324, some 336, some 350, some 364, some 378, some 392, some 406, some 420, some 434, some 448, some 464]

end Erdos617.R8
