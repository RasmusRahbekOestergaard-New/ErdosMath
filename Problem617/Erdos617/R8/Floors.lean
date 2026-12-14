import Erdos617.R8.Table

/-!
# Erdős Problem 617, r = 8: the edge floors

The family `Fam a`: vertex sets of the target colour with the nine-set cap, the colour density,
independence number at most `a` and no eight-clique. Given the emptiness results of the ladder
and the two imported floors on 23 and 24 vertices, the rows of `Table.lean` hold for these
families.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Erdos617.R8

open Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The Turán floor for independence number eight, doubled. -/
def t8 (n : ℕ) : ℕ := (trow8.getD n (some 0)).getD 0

variable (G) in
/-- Colour density: the other seven colours each span at least `t8 |S| / 2` edges in `S`. -/
def Dens (W : Finset V) : Prop := ∀ S ⊆ W, P G S + 7 * t8 S.card ≤ S.card * (S.card - 1)

lemma Dens.mono {W W' : Finset V} (h : Dens G W) (hW : W' ⊆ W) : Dens G W' :=
  fun S hS => h S (hS.trans hW)

variable (G) in
/-- The family of the recursion. -/
def Fam (a : ℕ) (W : Finset V) : Prop :=
  Cap9 G W ∧ Dens G W ∧ AlphaLe G W a ∧ ¬ HasK8 G W

lemma getD_of_length_le {l : List (Option ℕ)} {m : ℕ} (h : l.length ≤ m) :
    l.getD m (some 0) = some 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma fam_nn {a : ℕ} {W : Finset V} (hW : Fam G (a + 1) W) {x : V} (hx : x ∈ W) :
    Fam G a (nn G x W) :=
  ⟨hW.1.mono (nn_subset x W), hW.2.1.mono (nn_subset x W), alpha_nn hx hW.2.2.1,
    fun h => hW.2.2.2 (h.mono (nn_subset x W))⟩

lemma fam_acc {a : ℕ} {W : Finset V} (hW : Fam G a W) {x : V} (hx : x ∈ W)
    (hmin : ∀ y ∈ W, dg G x W ≤ dg G y W) : P G (nn G x W) + gain (dg G x W) ≤ P G W :=
  accounting8 hx hmin hW.1 hW.2.2.2

lemma holds_row1 : Holds G (Fam G 1) row1 := by
  intro W hW
  have hq : Clq G W := by
    intro x hx y hy hxy
    by_contra hn
    have hI : Indep G {x, y} := by
      intro u hu w hw huw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl huw
      · exact hn
      · exact fun h => hn h.symm
      · exact absurd rfl huw
    have := hW.2.2.1 {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) hI
    rw [Finset.card_pair hxy] at this; omega
  have hm : W.card ≤ 7 := by
    by_contra h
    obtain ⟨B, hBW, hBc⟩ := Finset.exists_subset_card_eq (s := W) (n := 8) (by omega)
    exact hW.2.2.2 ⟨B, hBW, hBc, hq.mono hBW⟩
  have hP := P_of_clq hq
  have key : ∀ m ≤ 7, row1.getD m (some 0) = some (m * (m - 1)) := by decide
  rw [key _ hm, hP]
  exact le_rfl

section floors

variable (E2 : ∀ W : Finset V, Fam G 2 W → 16 ≤ W.card → False)
  (E3 : ∀ W : Finset V, Fam G 3 W → 25 ≤ W.card → False)
  (E4 : ∀ W : Finset V, Fam G 4 W → 36 ≤ W.card → False)
  (F23 : ∀ W : Finset V, Fam G 3 W → W.card = 23 → 182 ≤ P G W)
  (F24 : ∀ W : Finset V, Fam G 3 W → W.card = 24 → 212 ≤ P G W)

include E2 in
lemma holds_row2 : Holds G (Fam G 2) row2 :=
  step_sound (Fam G 1) (Fam G 2) (by decide : rowCheck gain row1 row2 (fun m => decide (16 ≤ m)) = true)
    holds_row1 (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E2 W hW (by simpa using he))

include E2 E3 in
lemma holds_row3gen : Holds G (Fam G 3) row3gen :=
  step_sound (Fam G 2) (Fam G 3)
    (by decide : rowCheck gain row2 row3gen (fun m => decide (25 ≤ m)) = true)
    (holds_row2 E2) (fun W hW x hx _ => fam_nn hW hx) (fun W hW x hx hmin => fam_acc hW hx hmin)
    (fun W hW he => E3 W hW (by simpa using he))

include E2 E3 F23 F24 in
lemma holds_row3 : Holds G (Fam G 3) row3 := by
  intro W hW
  have hg := holds_row3gen E2 E3 W hW
  have key : ∀ m < 66, m ≠ 23 → m ≠ 24 → row3.getD m (some 0) = row3gen.getD m (some 0) := by
    decide
  by_cases h23 : W.card = 23
  · rw [h23]; exact F23 W hW h23
  by_cases h24 : W.card = 24
  · rw [h24]; exact F24 W hW h24
  by_cases hm : W.card < 66
  · rw [key _ hm h23 h24]; exact hg
  · rw [getD_of_length_le (by simp [row3]; omega)]; exact Nat.zero_le _

include E2 E3 E4 F23 F24 in
lemma holds_row4 : Holds G (Fam G 4) row4 :=
  step_sound (Fam G 3) (Fam G 4)
    (by decide : rowCheck gain row3 row4 (fun m => decide (36 ≤ m)) = true)
    (holds_row3 E2 E3 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => E4 W hW (by simpa using he))

include E2 E3 E4 F23 F24 in
lemma holds_row5 : Holds G (Fam G 5) row5 :=
  step_sound (Fam G 4) (Fam G 5) (by decide : rowCheck gain row4 row5 (fun _ => false) = true)
    (holds_row4 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 E4 F23 F24 in
lemma holds_row6 : Holds G (Fam G 6) row6 :=
  step_sound (Fam G 5) (Fam G 6) (by decide : rowCheck gain row5 row6 (fun _ => false) = true)
    (holds_row5 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

include E2 E3 E4 F23 F24 in
lemma holds_row7 : Holds G (Fam G 7) row7 :=
  step_sound (Fam G 6) (Fam G 7) (by decide : rowCheck gain row6 row7 (fun _ => false) = true)
    (holds_row6 E2 E3 E4 F23 F24) (fun W hW x hx _ => fam_nn hW hx)
    (fun W hW x hx hmin => fam_acc hW hx hmin) (fun W hW he => by simp at he)

end floors

end Erdos617.R8
