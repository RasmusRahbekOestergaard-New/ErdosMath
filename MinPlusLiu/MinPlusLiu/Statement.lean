/-
The claims of «Min-plus products via sparse modular listing» (Yilin Liu, 13 December 2026) on the
word RAM. Imports nothing, proves nothing.

The machine, `BigO` and `Problem.SolvedInTime` are copied unchanged from `Submission/EndStatement.lean`
(Copyright 2026 Anthropic, PBC, Apache 2.0), so that the statements below mean the same thing as the
3SUM and APSP statements already in this repository. Only the integer row of Theorem 1.1 is stated:
the real rows use a word RAM with real registers (Appendix G of the paper), which is not modelled.
-/

namespace MinPlusLiu.Statement

/-- `i j k` name cells, `l` a position in the program, `[i]` is the word in cell `i`. The only constant is 1. -/
inductive Instr where
  | one (i : Int)             -- [i] := 1
  | add (i j k : Int)         -- [i] := [j] + [k]
  | sub (i j k : Int)         -- [i] := [j] - [k]
  | mul (i j k : Int)         -- [i] := [j] * [k]
  | load (i j : Int)          -- [i] := [[j]]
  | store (i j : Int)         -- [[i]] := [j]
  | bltz (i : Int) (l : Nat)  -- if [i] < 0, go to position l
  | accept
  | reject

/-- The verdict and the final memory, if `P`, run from position `pc` on memory `m`, halts within `t` steps. -/
def exec {W : Nat} (P : List Instr) : (t pc : Nat) → (m : Int → BitVec W) → Option (Bool × (Int → BitVec W))
  | 0, _, _ => none
  | t + 1, pc, m =>
    let write (i : Int) (v : BitVec W) := exec P t (pc + 1) fun x => if x = i then v else m x
    match P.getD pc .reject with
    | .one i => write i 1
    | .add i j k => write i (m j + m k)
    | .sub i j k => write i (m j - m k)
    | .mul i j k => write i (m j * m k)
    | .load i j => write i (m (m j).toInt)
    | .store i j => write (m i).toInt (m j)
    | .bltz i l => exec P t (if (m i).toInt < 0 then l else pc + 1) m
    | .accept => some (true, m)
    | .reject => some (false, m)

/-- The memory at the start: `ws` in cells 0, 1, 2, …, and 0 in every other cell. -/
def loadWords (W : Nat) (ws : List Int) : Int → BitVec W :=
  fun a => if a < 0 then 0 else BitVec.ofInt W (ws.getD a.toNat 0)

/-- `T(n) = O(n^r)`, both sides raised to the power `r.den`. -/
def BigO (T : Nat → Nat) (r : Rat) : Prop :=
  ∃ K : Nat, ∀ n ≥ 2, T n ^ r.den ≤ K * n ^ r.num.toNat

structure Problem where
  Instance : Nat → Type
  input {n : Nat} : Instance n → List Int
  yes {n : Nat} : Instance n → Prop := fun _ => True
  output {n : Nat} : Instance n → (Nat → Int) → Prop := fun _ _ => True

def Problem.SolvedBy (Q : Problem) {n : Nat} (x : Q.Instance n) (P : List Instr) (W t : Nat) : Prop :=
  ∃ verdict m, exec P t 0 (loadWords W ((n : Int) :: Q.input x)) = some (verdict, m) ∧
    (verdict = true ↔ Q.yes x) ∧ Q.output x fun a => (m (1 + (Q.input x).length + a : Nat)).toInt

/-- «a word RAM with `Θ(log n)`-bit words», «Integers in `[−V, V]`, `V = n^O(1)`»: for every `κ`, one
program `P`, word-length factor `b` and time bound `T` for all instances. -/
def Problem.SolvedInTime (Q : Problem) (r : Rat) : Prop :=
  ∀ κ : Nat, ∃ (P : List Instr) (b : Nat) (T : Nat → Nat), BigO T r ∧
    ∀ (n : Nat) (x : Q.Instance n), (∀ a ∈ Q.input x, a.natAbs ≤ n ^ κ) → ∀ W ≥ b * (Nat.log2 n + 1),
      Q.SolvedBy x P W (T n)

def rowByRow {n : Nat} (w : Fin n → Fin n → Int) : List Int :=
  (List.ofFn fun u => List.ofFn fun v => w u v).flatten

/-- Theorem 1.1: «the following bounds include a witness `kᵢⱼ` for every entry». Output, two cells for
each `(i, j)` row by row: the minimum `(A ⋆ B)ᵢⱼ`, then an index `k` attaining it. -/
def MinPlusWithWitness : Problem where
  Instance n := (Fin n → Fin n → Int) × (Fin n → Fin n → Int)
  input := fun (A, B) => rowByRow A ++ rowByRow B
  output := fun {n} (A, B) out => ∀ i j : Fin n,
    let val := out (2 * (i.val * n + j.val))
    let wit := out (2 * (i.val * n + j.val) + 1)
    ∃ k : Fin n, wit = k.val ∧ val = A i k + B k j ∧ ∀ k', val ≤ A i k' + B k' j

/-- Theorem 1.1, first row: «Integers in `[−V, V]`, `V = n^O(1)`. Deterministic. `O(n^2.8543)`.» -/
def Theorem_1_1_integer : Prop :=
  MinPlusWithWitness.SolvedInTime 2.8543

/-- A path and its total weight; it may repeat vertices. -/
inductive Path {n : Nat} (w : Fin n → Fin n → Option Int) : Fin n → Fin n → Int → Prop
  | nil (i : Fin n) : Path w i i 0
  | cons {i j k : Fin n} {d e : Int} : w i j = some d → Path w j k e → Path w i k (d + e)

/-- As `EndStatement.APSP`: the 0/1 edge matrix, then the weights with 0 for no edge. Output, two
cells for each `(i, j)`: 1 if there is a path, else 0; then the distance. -/
def APSP : Problem where
  Instance n := {w : Fin n → Fin n → Option Int // ∀ i d, Path w i i d → 0 ≤ d}
  input := fun ⟨w, _⟩ => rowByRow (fun i j => if (w i j).isSome then 1 else 0) ++ rowByRow fun i j => (w i j).getD 0
  output := fun {n} ⟨w, _⟩ out => ∀ i j : Fin n,
    let flag := out (2 * (i.val * n + j.val))
    let dist := out (2 * (i.val * n + j.val) + 1)
    (flag = 1 ∧ Path w i j dist ∧ ∀ e, Path w i j e → dist ≤ e) ∨ (flag = 0 ∧ ∀ e, ¬ Path w i j e)

/-- Corollary 10.1, integer row: «All-pairs shortest-path distances in a directed graph without
negative cycles satisfy the three bounds of Theorem 1.1». -/
def Corollary_10_1_integer : Prop :=
  APSP.SolvedInTime 2.8543

/-- Theorem 3.1 enters only through its rate: «A single chart can be solved deterministically with
rate `σ = 2.85429`». The integer part of Theorem 1.1 uses `3 − p < σ < 2.8543` with `p = .31801111`. -/
def p : Rat := 0.31801111
def σ : Rat := 2.85429

end MinPlusLiu.Statement
