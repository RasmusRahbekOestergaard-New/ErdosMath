import Submission.BOne.TicketData
import Submission.Close.Layer.Reader

/-! One directory suffices. Every left key is inserted at all binary
prefixes of its row index. No second exclusion dictionary is built.
All coincident positions survive until the final representation test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join
open Word3 Word3.Ram BOne BOne.Arrays BOne.Interval

variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d M T q : X → ℕ} {f : (x : X) → Fin (N x) → ℕ}

def directory (d : X → ℕ) {N : X → ℕ} (f : (x : X) → Fin (N x) → ℕ)
    (x : X) := value (d x) (f x) (fun _ => 0)

structure Left (C : Context X) (N d : X → ℕ) (f : (x : X) → Fin (N x) → ℕ) : Prop where
  width : Width C d
  count : NatFast C N
  fits : ∀ x, N x ≤ 2^d x
  read : ReadEach C N f
  bound : ∀ x i, f x i < 2^d x

theorem Left.pull (a : Left C N d f) (e : Embeds E C π) :
    Left E (N ∘ π) (d ∘ π) (fun y => f (π y)) :=
  ⟨a.width.pull e,e.nat a.count,fun _ => a.fits _,fun i => a.read (e.chain i),
    fun _ => a.bound _⟩

theorem Left.data (a : Left C N d f) : Data C N d f (fun _ _ => 0) :=
  ⟨a.width,a.count,a.fits,a.read,fun _ _ _ => NatFast.const _ _,
    fun x i => ⟨a.bound x i,Nat.pow_pos (by decide : 0 < 2)⟩⟩

theorem Left.counts (a : Left C N d f) (h : Dict.Lookup C (directory d f))
    (u : NatFast C q) :
    Counts C N d (fun x i => f x i = q x) := by
  refine ⟨a.count,a.width,a.fits,?_⟩
  intro Y D π e k b v w hk hb
  have r := h e (addr_fast (a.width.pull e) (e.nat u) (.const D 0) v w)
  apply r.change
  intro y
  have pos : 0 < 2^d (π y) := Nat.pow_pos (by decide)
  have lt : b y < 2^d (π y) := by
    rcases hb y with ht | ht
    · exact ht.trans_le (a.fits _)
    · rwa [ht]
  have z := Interval.result (f := f (π y)) (g := fun _ => 0) (a.fits _) (fun _ => pos)
    (q (π y)) 0 (k y) (b y) pos (hk _) lt
  simpa [directory] using z

theorem Left.use (a : Left C N d f) (m : NatFast C M)
    {u : (x : X) → Fin (M x) → ℤ}
    (body : ∀ ⦃Y : Type⦄ ⦃D : Context Y⦄ ⦃π : Y → X⦄, Embeds D C π →
      Dict.Lookup D (fun y => directory d f (π y)) →
      Adds D (fun _ => 0) (T ∘ π) (M := M ∘ π) (fun y => u (π y))) :
    Adds C (Interval.words N d) (fun x => Interval.rows N d x + T x) u := by
  have h := a.data.input.use (S := fun _ => 0) (T := T)
    (f := u) (NatFast.const C 0) m body
  exact h.enlarge (fun _ => Nat.zero_add _ |>.le) (fun _ => le_rfl)

/-- Exact directory allocation before the caller's accumulator. -/
theorem slots (N d : X → ℕ) (x : X) :
    Interval.words N d x = 23 + N x*(d x+1)*(2+12*d x) := by
  unfold Interval.words Interval.rows Dict.room Dict.size Dict.head Trie.Batch.span Trie.past Trie.edge
  ring

end Close.Join
