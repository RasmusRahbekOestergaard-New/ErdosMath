import Mathlib
import Definitions.Def_MilnorConjecture_MilnorK

/-!
# Steinberg symbols

A Steinberg symbol on a field `F` with values in an abelian group `A` is a map
`B : Fˣ → Fˣ → A` that is multiplicative in each variable and satisfies `B x y = 0` whenever
`x + y = 1`. Milnor's `K₂` of `F` is the universal target of such a map (Matsumoto). We prove
the classical identities `B x (-x) = 0`, `B x y = -B y x`, `B x x = B x (-1)`, and that every
Steinberg symbol on a finite field vanishes (Steinberg).
-/

namespace KTheoryExtra

variable {F : Type*} [Field F] {A : Type*} [AddCommGroup A]

/-- A Steinberg symbol: bimultiplicative, and zero on pairs summing to `1`. -/
structure IsSteinbergSymbol (B : Fˣ → Fˣ → A) : Prop where
  mul_left : ∀ x y z, B (x * y) z = B x z + B y z
  mul_right : ∀ x y z, B x (y * z) = B x y + B x z
  steinberg : ∀ x y : Fˣ, (x : F) + y = 1 → B x y = 0

namespace IsSteinbergSymbol

variable {B : Fˣ → Fˣ → A} (hB : IsSteinbergSymbol B)
include hB

private theorem one_left (y : Fˣ) : B 1 y = 0 := by
  have := hB.mul_left 1 1 y; simp at this; exact this

private theorem one_right (x : Fˣ) : B x 1 = 0 := by
  have := hB.mul_right x 1 1; simp at this; exact this

private theorem inv_left (x y : Fˣ) : B x⁻¹ y = -B x y := by
  have := hB.mul_left x x⁻¹ y
  rw [mul_inv_cancel, hB.one_left] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

private theorem inv_right (x y : Fˣ) : B x y⁻¹ = -B x y := by
  have := hB.mul_right x y y⁻¹
  rw [mul_inv_cancel, hB.one_right] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

private theorem pow_left (x y : Fˣ) (n : ℕ) : B (x ^ n) y = n • B x y := by
  induction n with
  | zero => simp [hB.one_left]
  | succ n ih => rw [pow_succ, hB.mul_left, ih, succ_nsmul]

private theorem pow_right (x y : Fˣ) (n : ℕ) : B x (y ^ n) = n • B x y := by
  induction n with
  | zero => simp [hB.one_right]
  | succ n ih => rw [pow_succ, hB.mul_right, ih, succ_nsmul]

/-- `{x, -x} = 0`. -/
private theorem neg_right (x : Fˣ) : B x (-x) = 0 := by
  by_cases hx : (x : F) = 1
  · rw [show x = 1 from Units.ext hx, hB.one_left]
  have h1 : (1 : F) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h2 : (1 : F) - (x⁻¹ : Fˣ) ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, Units.val_inv_eq_inv_val, inv_eq_one]; exact hx
  set u : Fˣ := Units.mk0 _ h1
  set v : Fˣ := Units.mk0 _ h2
  have hx0 : (x : F) ≠ 0 := x.ne_zero
  have huv : -x = u * v⁻¹ := by
    ext
    simp only [Units.val_neg, Units.val_mul, Units.val_mk0, u, v, Units.val_inv_eq_inv_val]
    have : (1 : F) - (x : F)⁻¹ ≠ 0 := by rwa [Units.val_inv_eq_inv_val] at h2
    field_simp
    ring
  rw [huv, hB.mul_right, hB.inv_right, hB.steinberg x u (by simp [u]),
    show B x v = -B x⁻¹ v from by rw [hB.inv_left, neg_neg],
    hB.steinberg x⁻¹ v (by simp [v])]
  simp

/-- Antisymmetry: `{x, y} = -{y, x}`. -/
private theorem antisymm (x y : Fˣ) : B x y = -B y x := by
  have h := hB.neg_right (x * y)
  rw [hB.mul_left, show -(x * y) = -x * y by simp, hB.mul_right, hB.neg_right,
    show -x * y = x * -y by simp, hB.mul_right, hB.neg_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `{x, x} = {x, -1}`. -/
private theorem self_eq_neg_one (x : Fˣ) : B x x = B x (-1) := by
  have h := hB.neg_right x
  rw [show -x = -1 * x by simp, hB.mul_right] at h
  rw [eq_neg_of_add_eq_zero_right h, ← hB.inv_right]; simp

/-- `2 • {x, -1} = 0`. -/
private theorem two_nsmul_neg_one (x : Fˣ) : 2 • B x (-1) = 0 := by
  rw [two_nsmul, ← hB.mul_right]; simp [hB.one_right]

end IsSteinbergSymbol

/-- In a finite field of odd characteristic some `u` has `u` and `1 - u` both non-squares. -/
private theorem exists_not_isSquare_and_not_isSquare_one_sub [Fintype F] (hF : ringChar F ≠ 2) :
    ∃ u : F, ¬IsSquare u ∧ ¬IsSquare (1 - u) := by
  by_contra! h
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hF
  have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by simp⟩
  classical
  set S : Finset F := Finset.univ.filter (fun s ↦ IsSquare s ∧ s ≠ 0)
  have h1 : (1 : F) ∈ S := by simp [S]
  have hmaps : ∀ s ∈ S, 1 - ν * s ∈ S.erase 1 := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨⟨t, rfl⟩, hs0⟩ := hs
    have ht : t ≠ 0 := by rintro rfl; simp at hs0
    have hns : ¬IsSquare (ν * (t * t)) := by
      rintro ⟨r, hr⟩
      exact hν ⟨r / t, by field_simp; linear_combination hr⟩
    have hsq := h _ hns
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hsq, ?_⟩
    · intro h1'; apply hν0; have : ν * (t * t) = 0 := by linear_combination -h1'
      simpa [ht] using this
    · intro h0; apply hns; rw [show ν * (t * t) = 1 by linear_combination -h0]; exact ⟨1, by simp⟩
  have hinj : Set.InjOn (fun s ↦ 1 - ν * s) S := by
    intro a _ b _ hab
    simpa [hν0] using hab
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_erase_of_mem h1] at this
  have : 0 < S.card := Finset.card_pos.mpr ⟨1, h1⟩
  omega

namespace IsSteinbergSymbol

variable {B : Fˣ → Fˣ → A} (hB : IsSteinbergSymbol B)
include hB

/-- **Steinberg symbols on a finite field vanish**: `K₂` of a finite field is trivial. -/
private theorem eq_zero_of_finite [Finite F] (x y : Fˣ) : B x y = 0 := by
  have := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hpow : ∀ z : Fˣ, ∃ n : ℕ, g ^ n = z := fun z ↦ by
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (hg z); exact ⟨n, hn⟩
  have hgg : B g g = 0 := by
    by_cases h2 : ringChar F = 2
    · have h1 : (-1 : F) = 1 := neg_one_eq_one_iff.mpr h2
      rw [hB.self_eq_neg_one, show (-1 : Fˣ) = 1 from Units.ext (by simpa using h1),
        hB.one_right]
    obtain ⟨u, hu, hu'⟩ := exists_not_isSquare_and_not_isSquare_one_sub h2
    have hu0 : u ≠ 0 := by rintro rfl; exact hu ⟨0, by simp⟩
    have hu1 : 1 - u ≠ 0 := by intro h; exact hu' ⟨0, by simp [h]⟩
    have hodd : ∀ (w : F) (hw : w ≠ 0), ¬IsSquare w → ∀ n : ℕ, g ^ n = Units.mk0 w hw → Odd n := by
      intro w hw hns n hn
      by_contra hev
      obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hev
      apply hns
      refine ⟨((g ^ r : Fˣ) : F), ?_⟩
      have := congrArg Units.val hn
      simp only [Units.val_mk0] at this
      rw [← this, pow_add, Units.val_mul]
    have h2gg : 2 • B g g = 0 := by rw [hB.self_eq_neg_one]; exact hB.two_nsmul_neg_one g
    have hoddsmul : ∀ n : ℕ, Odd n → n • B g g = B g g := by
      rintro n ⟨c, rfl⟩
      rw [add_nsmul, mul_nsmul, h2gg, smul_zero, zero_add, one_nsmul]
    obtain ⟨m, hm⟩ := hpow (Units.mk0 u hu0)
    obtain ⟨k, hk⟩ := hpow (Units.mk0 (1 - u) hu1)
    have hst := hB.steinberg (Units.mk0 u hu0) (Units.mk0 (1 - u) hu1) (by simp)
    rw [← hm, ← hk, hB.pow_left, hB.pow_right, hoddsmul k (hodd _ hu1 hu' k hk),
      hoddsmul m (hodd _ hu0 hu m hm)] at hst
    exact hst
  obtain ⟨a, rfl⟩ := hpow x
  obtain ⟨b, rfl⟩ := hpow y
  rw [hB.pow_left, hB.pow_right, hgg, smul_zero, smul_zero]

end IsSteinbergSymbol

/-- **Steinberg (1962)**: on a finite field every Steinberg symbol is trivial, i.e. every map
`B : Fˣ → Fˣ → A` to an abelian group that is multiplicative in each variable and vanishes on
pairs with `x + y = 1` is zero. -/
private theorem steinberg_symbol_eq_zero_of_finite [Finite F] (B : Fˣ → Fˣ → A)
    (hl : ∀ x y z, B (x * y) z = B x z + B y z) (hr : ∀ x y z, B x (y * z) = B x y + B x z)
    (hs : ∀ x y : Fˣ, (x : F) + y = 1 → B x y = 0) (x y : Fˣ) : B x y = 0 :=
  (IsSteinbergSymbol.mk hl hr hs).eq_zero_of_finite x y

end KTheoryExtra

/-!
# Basic Milnor K-theory

Results about the Milnor K-groups `MilnorConjecture.MilnorK F n` and the symbols
`MilnorConjecture.symbol` of the Prove2Me definition `Def_MilnorConjecture_MilnorK`.
-/

open scoped TensorProduct

namespace KTheoryExtra

open MilnorConjecture

variable {F : Type} [Field F]

private theorem ofMul_update {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (v : Fˣ) :
    (fun l ↦ Additive.ofMul (Function.update a i v l)) =
      Function.update (fun l ↦ Additive.ofMul (a l)) i (Additive.ofMul v) := by
  ext l; by_cases hl : l = i
  · subst hl; simp
  · simp [Function.update_of_ne hl]

/-- Symbols are multiplicative in each slot. -/
private theorem symbol_update_mul {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
    symbol (Function.update a i (x * y)) =
      symbol (Function.update a i x) + symbol (Function.update a i y) := by
  simp only [symbol]
  rw [← map_add, ofMul_update, ofMul_update, ofMul_update, ofMul_mul,
    MultilinearMap.map_update_add]

/-- The Steinberg relation: a symbol with two adjacent entries summing to `1` vanishes. -/
private theorem symbol_eq_zero {n : ℕ} (a : Fin n → Fˣ) (i j : Fin n) (hij : (i : ℕ) + 1 = j)
    (h : (a i : F) + (a j : F) = 1) : symbol a = 0 := by
  simp only [symbol, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a, i, j, hij, h, rfl⟩

/-- In the first two slots, the symbol is a Steinberg symbol. -/
private theorem isSteinbergSymbol_symbol {m : ℕ} (a : Fin (m + 2) → Fˣ) :
    IsSteinbergSymbol (fun x y : Fˣ ↦ symbol (Function.update (Function.update a 0 x) 1 y)) where
  mul_left x y z := by
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp [Fin.ext_iff]
    simp only [Function.update_comm h01]
    exact symbol_update_mul _ 0 x y
  mul_right x y z := symbol_update_mul _ 1 y z
  steinberg x y h := by
    have h01 : (1 : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
    refine symbol_eq_zero _ 0 1 (by simp) ?_
    simpa [Function.update_of_ne h01] using h

private theorem vec_two_eq (x y : Fˣ) :
    (![x, y] : Fin 2 → Fˣ) = Function.update (Function.update (fun _ ↦ 1) 0 x) 1 y := by
  ext i; fin_cases i <;> simp

private theorem isSteinbergSymbol_symbol_two :
    IsSteinbergSymbol (fun x y : Fˣ ↦ (symbol ![x, y] : MilnorK F 2)) := by
  simp only [vec_two_eq]
  exact isSteinbergSymbol_symbol (m := 0) _

/-- `{x, -x} = 0` in `K₂ᴹ(F)`. -/
private theorem symbol_neg_right (x : Fˣ) : (symbol ![x, -x] : MilnorK F 2) = 0 :=
  isSteinbergSymbol_symbol_two.neg_right x

/-- Symbols in `K₂ᴹ(F)` are antisymmetric: `{x, y} = -{y, x}`. -/
private theorem symbol_antisymm (x y : Fˣ) : (symbol ![x, y] : MilnorK F 2) = -symbol ![y, x] :=
  isSteinbergSymbol_symbol_two.antisymm x y

/-- `{x, x} = {x, -1}` in `K₂ᴹ(F)`. -/
private theorem symbol_self (x : Fˣ) : (symbol ![x, x] : MilnorK F 2) = symbol ![x, -1] :=
  isSteinbergSymbol_symbol_two.self_eq_neg_one x

/-- `{x, x}` is `2`-torsion in `K₂ᴹ(F)`. -/
private theorem two_nsmul_symbol_self (x : Fˣ) : 2 • (symbol ![x, x] : MilnorK F 2) = 0 := by
  rw [symbol_self]; exact isSteinbergSymbol_symbol_two.two_nsmul_neg_one x

/-- The symbols generate `K_nᴹ(F)` as an abelian group. -/
private theorem closure_range_symbol (n : ℕ) :
    AddSubgroup.closure (Set.range (symbol : (Fin n → Fˣ) → MilnorK F n)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ z
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul]
    refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨fun l ↦ (f l).toMul, ?_⟩)) r
    simp [symbol]
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **Milnor K-theory of a finite field vanishes in degrees `≥ 2`** (Steinberg). -/
private theorem milnorK_eq_zero_of_finite [Finite F] {n : ℕ} (hn : 2 ≤ n) (z : MilnorK F n) : z = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hz : z ∈ AddSubgroup.closure (Set.range (symbol : (Fin (m + 2) → Fˣ) → MilnorK F (m + 2))) :=
    (closure_range_symbol (F := F) _).symm ▸ AddSubgroup.mem_top z
  have hsym : ∀ a : Fin (m + 2) → Fˣ, symbol a = 0 := fun a ↦ by
    have := (isSteinbergSymbol_symbol a).eq_zero_of_finite (a 0) (a 1)
    simpa only [Function.update_eq_self] using this
  induction hz using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hsym a
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | neg x _ hx => rw [hx, neg_zero]

/-- `K₂ᴹ` of a finite field is trivial. -/
private theorem milnorK_two_eq_zero_of_finite [Finite F] (z : MilnorK F 2) : z = 0 :=
  milnorK_eq_zero_of_finite le_rfl z

private theorem steinberg_zero : steinberg F 0 = ⊥ := by
  rw [steinberg, Submodule.span_eq_bot]
  rintro x ⟨a, i, _⟩; exact i.elim0

private theorem steinberg_one : steinberg F 1 = ⊥ := by
  rw [steinberg, Submodule.span_eq_bot]
  rintro x ⟨a, i, j, hij, _⟩; omega

/-- **`K₀ᴹ(F) ≅ ℤ`**, sending the empty symbol to `1`. -/
private theorem exists_milnorK_zero_equiv :
    ∃ e : MilnorK F 0 ≃+ ℤ, e (symbol ![]) = 1 := by
  refine ⟨((Submodule.quotEquivOfEqBot _ steinberg_zero).trans
    (PiTensorProduct.isEmptyEquiv (R := ℤ) (s := fun _ : Fin 0 ↦ Additive Fˣ) (Fin 0))).toAddEquiv, ?_⟩
  simp [symbol]

/-- **`K₁ᴹ(F) ≅ Fˣ`**, sending `{x}` to `x`. -/
private theorem exists_milnorK_one_equiv :
    ∃ e : MilnorK F 1 ≃+ Additive Fˣ, ∀ x : Fˣ, e (symbol ![x]) = Additive.ofMul x := by
  refine ⟨((Submodule.quotEquivOfEqBot _ steinberg_one).trans
    (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 ↦ Additive Fˣ) (0 : Fin 1))).toAddEquiv, fun x ↦ ?_⟩
  simp [symbol]

end KTheoryExtra

open MilnorConjecture in
theorem solution {F : Type} [Field F] {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
    symbol (Function.update a i (x * y)) =
      symbol (Function.update a i x) + symbol (Function.update a i y) :=
  KTheoryExtra.symbol_update_mul a i x y
