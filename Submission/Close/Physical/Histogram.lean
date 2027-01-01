import Submission.Close.Physical.Nine

/-! Exact integer comparisons for the two histogram tests, with no
division or approximation in the filtering program. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Physical
open Close.Color Close.Join Close.Join.Sheet Face.Rows.Table Finset
namespace Nine
variable {I T : Type} [Fintype I]

abbrev Plan (T I : Type) := T → I → Site

def source (L : Plan T I) (t : T) (j : I × Plane) : Bool :=
  decide (j.2 ∈ (L t j.1).points)

def bins (L : Plan T I) (t : T) (s : Shape) :=
  (univ : Finset I).filter (fun i => (L t i).kind = s)

def population (x : Bits I Plane) (i : I) :=
  ((univ : Finset Plane).filter (fun j => x (i,j) = true)).card

def count (L : Plan T I) (t : T) (s : Shape) (x : Bits I Plane) (k : ℕ) :=
  ((bins L t s).filter (fun i => population x i = k)).card

def prescribed (L : Plan T I) (t : T) (x : Bits I Plane) :=
  ∀ (s : Shape) (k : Fin 10), 10^10 * count L t s x k.val =
    (bins L t s).card * (tilt s).getD k.val 0

def fair (L : Plan T I) (t : T) (x : Bits I Plane) :=
  ∀ (s : Shape) (k : Fin 10), 2^(9-width s) * count L t s x k.val =
    (bins L t s).card * (9-width s).choose k.val

def schedule (L : Plan T I) (Λ : ℕ) :=
  ∀ t s, 10^12 * (bins L t s).card = sites s * Λ

theorem source_count (L : Plan T I) (t : T) (i : I) :
    ((univ : Finset Plane).filter (fun j => source L t (i,j) = true)).card =
      width (L t i).kind := by
  simp only [source,decide_eq_true_eq,filter_mem_eq_inter,univ_inter,Site.card]

theorem population_le (x : Bits I Plane) (i : I) : population x i < 10 := by
  have h := card_filter_le (univ : Finset Plane) (fun j => x (i,j) = true)
  rw [card_univ,Fintype.card_congr slot,Fintype.card_fin] at h
  exact Nat.lt_succ_of_le h

structure Decoder (P A E U T I : Type) where
  plan : Plan T I
  weight : I → P
  off : T → P
  spares : Finset T → P × P
  rowBias : T → (A × E) × U
  rowCoeff : T → I × Plane → (A × E) × U
  column : T → Bits I Plane → A
  approved : T → Bits I Plane → Bool

variable {P A E U : Type}

def Decoder.tiles (d : Decoder P A E U T I) : Tiles P A E U T I Plane where
  mask := source d.plan
  weight := d.weight
  offset := d.off
  spare := d.spares
  bias := d.rowBias
  digit := d.rowCoeff
  rest := d.column
  rowOK t x := decide (fair d.plan t x ∧ d.approved t x = true)
  supply t x := decide (prescribed d.plan t x)

variable {G : Type} [AddCommGroup G] [Fintype G] [AddCommGroup T] [Fintype T]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (d : Decoder P A E U T I) (μ : Motion G T I Plane)

def Decoder.board := d.tiles.board μ

theorem Decoder.screen (b : Board.Batch G T) (v : (d.board μ).Eye μ b) :
    (d.board μ).screen μ b v ↔
      (fair d.plan b.2 ((d.board μ).rowBits ((d.board μ).view μ b v)) ∧
        d.approved b.2 ((d.board μ).rowBits ((d.board μ).view μ b v)) = true) ∧
      prescribed d.plan (b.2 + μ.tag b.1)
        ((d.board μ).colBits (μ.turn b.1 ((d.board μ).view μ b v))) := by
  simp only [Board.screen,Board.oldOK,Board.newOK,Decoder.board,Tiles.board,Decoder.tiles,
    Motion.turn,Board.view,decide_eq_true_eq]

theorem Decoder.invariant (g : G) (x : Word T I Plane) :
    head ((d.board μ).index (μ.turn g x)) = head ((d.board μ).index x) :=
  d.tiles.header μ g x

end Nine
end Close.Physical
