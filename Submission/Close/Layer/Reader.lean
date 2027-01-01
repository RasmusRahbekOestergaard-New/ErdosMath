import Submission.Close.Layer.Tape

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color.Sample
open Word3 Word3.Ram

variable {P A E U W : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {l k u : ℕ}
    {Y : Type} {D : Context Y} {S : Sample l k u P A E U W → ℕ}
    {π : Y → Launch.Env (Sample l k u P A E U W)}
    {z : (y : Y) → (π y).1.Point}

theorem read_m (S : Sample l k u P A E U W → ℕ) (hb : 1 < Fintype.card (Site l P A E)^k) :
    Width (Launch.context size words S) (fun x => x.1.m) :=
  Launch.power_read size words S hb m power

theorem read_one (e : Embeds D (Launch.context size words S) π)
    (h : Coordinate D (n := fun y => (π y).1.m*k) z)
    (w : Width D (fun y => (π y).1.m*k)) (i : Fin 8) {f : Y → ℤ}
    (v : ∀ y, (π y).1.value (z y) i = f y) (b : Bound D.n (fun y => (f y).natAbs)) :
    Fast D f := by
  have ad : NatFast D (fun y => (position (z y)).val) :=
    (h.high.pair h.low).pack w Fintype.card_pos (Fintype.equivFin (Site l P A E))
  have sz := e.nat (Launch.size_read size words S)
  have atWord : NatFast D (fun y => (π y).1.addr (z y) i) :=
    (ad.add (sz.mul (NatFast.const D i.val))).add (NatFast.const D 1)
  exact Launch.port e atWord (fun y => (π y).1.addr_lt (z y) i)
    (fun y => ((π y).1.read (z y) i).trans (v y)) b

theorem read_color {F : Type} [Fintype F] [Nonempty F]
    (e : Embeds D (Launch.context size words S) π)
    (h : Coordinate D (n := fun y => (π y).1.m*k) z)
    (w : Width D (fun y => (π y).1.m*k)) (i : Fin 8)
    (a : (y : Y) → Ax ((π y).1.m*k) F)
    (v : ∀ y, (π y).1.value (z y) i = ↑(pack (a y))) :
    Series D (N := fun y => (π y).1.m*k) a := by
  apply Series.unpack Fintype.card_pos (Fintype.equivFin F) w
  refine read_one e h w i v ((w.short.pow (Fintype.card F)).of_le ?_)
  intro y
  rw [Int.natAbs_natCast]
  exact (numbering F _ (a y)).isLt.le

theorem ready (S : Sample l k u P A E U W → ℕ) (hb : 1 < Fintype.card (Site l P A E)^k) :
    Ready (Launch.context size words S) (fun x => x.1.m*k) (fun x => x.1.L) := by
  intro Y D π e z h
  have w : Width D (fun y => (π y).1.m*k) := ((read_m S hb).pull e).right k
  refine ⟨read_one e h w 0 (fun _ => rfl) ⟨u,?_⟩,
    read_one e h w 1 (fun _ => rfl) ⟨u,?_⟩,
    read_color e h w 2 _ (fun _ => rfl),read_color e h w 3 _ (fun _ => rfl),
    read_color e h w 4 _ (fun _ => rfl),read_color e h w 5 _ (fun _ => rfl),
    read_color e h w 6 _ (fun _ => rfl),read_color e h w 7 _ (fun _ => rfl)⟩
  · exact fun y => ((π y).1.left (z y)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Launch.size_le e y) 2) _)
  · exact fun y => ((π y).1.right (z y)).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Launch.size_le e y) 2) _)

theorem space_bound (R : ℕ) (hb : 1 < Fintype.card (Site l P A E)^k) :
    Bound (size (l := l) (k := k) (u := u) (P := P) (A := A) (E := E) (U := U) (W := W))
      (fun x => x.space R) := by
  have wide : LogCount (size (l := l) (k := k) (u := u)
      (P := P) (A := A) (E := E) (U := U) (W := W)) m := by
    have h := (Launch.size_bound (size (l := l) (k := k) (u := u)
      (P := P) (A := A) (E := E) (U := U) (W := W))).log hb
    refine h.of_le ?_
    intro x
    rw [x.power,Nat.log_pow hb]
  exact (Bound.const _ (20*R)).mul ((wide.right k).pow (Layout.bank l P A E U W))

end Close.Color.Sample
