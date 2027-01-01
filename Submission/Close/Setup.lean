import Submission.Close.Native

namespace Close.Port
open Boost Boost.RAM Word3.Ram

/-- n is in cell 0. The other input words have length a*n+b. -/
def tape (n : ℕ) (xs : List ℤ) : Store := fun j => ((n : ℤ)::xs).getD j 0
def blank : Store := fun _ => 0

def peak (xs : List ℤ) (s : ℕ) : ℕ := 1 + xs.length + s
def bound (a b n : ℕ) (xs : List ℤ) (s w : ℕ) := peak xs s + n + a + b + 2*w + 4

def layout (a b n : ℕ) (xs : List ℤ) (s w f : ℕ) (wide : (w : ℤ) < 2^f) : Layout where
  input := tape n xs
  r := 1 + xs.length
  s := s
  w := w
  base := 1 + xs.length
  B := bound a b n xs s w
  f := f
  sep := le_rfl
  room := by unfold bound peak; omega
  word := by unfold bound; omega
  wide := wide

/-- Compute the actual base from the input length parameter n.
The coefficients a and b are static constants of the input format. -/
def prepare (a b : ℕ) : Cmd :=
  Literal.nat a ;;ₘ .size 2 ;;ₘ .bin .times 2 2 5 ;;ₘ
    Literal.nat (b+1) ;;ₘ .bin .plus 2 2 5

def setupTime (a b : ℕ) := 2*a + 2*b + 11

variable {a b n s w f : ℕ} {xs : List ℤ}

theorem outside (j : ℕ) : tape n xs (1 + xs.length + j) = 0 := by
  unfold tape
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_cons]; omega)]
  rfl

theorem prepare_run (s w f : ℕ) (wide : (w : ℤ) < 2^f) (len : xs.length = a*n+b) :
    ∃ u, Trace (bound a b n xs s w) (peak xs s) (prepare a b)
        (Native.initial ((n:ℤ)::xs)) u (setupTime a b) ∧
      Frame (layout a b n xs s w f wide) blank u := by
  let z := Native.initial ((n:ℤ)::xs)
  let B := bound a b n xs s w
  let H := peak xs s
  have size : 1 + (a*n+b) + s + n + a + b + 2*w + 4 = B := by
    simp [B, bound, peak, len]
  have hH : 0 < H := by unfold H peak; omega
  obtain ⟨v, ra, kv, hv⟩ := Literal.nat_run (s := z) H rfl rfl a (show a ≤ B by omega)
  have hmem : v.mem 0 = (n : ℤ) := by rw [kv.mem]; rfl
  have rn := Trace.size (B := B) v 2 (by rw [hmem]; omega) hH
  let v1 := v.put 2 (v.mem 0)
  have rt := Trace.calcOp (B := B) (H := H) v1 .times 2 2 5 (↑(a*n) : ℤ)
    (by simp [v1, State.put, Arith.eval, hmem, hv, mul_comm]) (by omega)
  let v2 := v1.put 2 (↑(a*n))
  have h0 : v.reg 0 = 1 := kv.low 0 (by decide)
  have h1 : v.reg 1 = 0 := kv.low 1 (by decide)
  obtain ⟨y, rb, ky, hy⟩ := Literal.nat_run (s := v2) H
    (by simp [v2, v1, State.put, h0]) (by simp [v2, v1, State.put, h1])
    (b+1) (show b+1 ≤ B by omega)
  have h2 : y.reg 2 = (↑(a*n) : ℤ) := ky.low 2 (by decide)
  have plus := Trace.calcOp (B := B) (H := H) y .plus 2 2 5 (↑(1+xs.length) : ℤ)
    (by simp only [Arith.eval, h2, hy, len, Nat.cast_add, Nat.cast_one]; omega) (by omega)
  have k : Keeps 2 z v2 :=
    ((kv.restrict (by decide : 2 ≤ 5)).extend le_rfl).extend le_rfl
  have total : Keeps 2 z (y.put 2 (↑(1+xs.length))) :=
    (k.trans (ky.restrict (by decide))).extend le_rfl
  refine ⟨_, (ra.seq (rn.seq (rt.seq (rb.seq plus)))).mono (by unfold setupTime; omega),
    total.low 0 (by decide), total.low 1 (by decide), rfl, ?_, ?_, ?_⟩
  · intro i _
    rw [total.mem]
    rfl
  · intro i _
    rw [total.mem]
    exact outside i
  · intro i
    exact Nat.zero_le _

def requested : Option ℕ → Cmd
  | none => .skip
  | some i => flag i

def valid (s : ℕ) : Option ℕ → Prop
  | none => True
  | some i => i < s

def answer (m : Store) : Option ℕ → Bool
  | none => true
  | some i => decide (m i ≠ 0)

def extra : Option ℕ → ℕ
  | none => 0
  | some i => 2*i+8

theorem requested_run {c : Layout} {m : Store} {v : State} (a : Frame c m v)
    (o : Option ℕ) (slot : valid c.s o) :
    ∃ z, Trace c.B c.top (requested o) v z (extra o) ∧ Frame c m z ∧
      (o.isSome = true → (z.reg 5).natAbs ≤ c.B) ∧
      Native.verdict o.isSome z = answer m o := by
  cases o with
  | none => exact ⟨v, .skip _, a, by simp, rfl⟩
  | some i =>
    obtain ⟨u, run, au, hb, e⟩ := flag_run a (i := i) slot
    exact ⟨u, run, au, fun _ => hb, by simp [Native.verdict, answer, e]⟩

end Close.Port
