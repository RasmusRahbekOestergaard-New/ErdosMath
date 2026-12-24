import Definitions.Def_MilnorConjecture_MilnorK
import KTheory.Steinberg

/-!
# Basic Milnor K-theory

Results about the Milnor K-groups `MilnorConjecture.MilnorK F n` and the symbols
`MilnorConjecture.symbol` of the Prove2Me definition `Def_MilnorConjecture_MilnorK`.
-/

open scoped TensorProduct

namespace KTheoryExtra

open MilnorConjecture

variable {F : Type} [Field F]

theorem ofMul_update {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (v : Fˣ) :
    (fun l ↦ Additive.ofMul (Function.update a i v l)) =
      Function.update (fun l ↦ Additive.ofMul (a l)) i (Additive.ofMul v) := by
  ext l; by_cases hl : l = i
  · subst hl; simp
  · simp [Function.update_of_ne hl]

/-- Symbols are multiplicative in each slot. -/
theorem symbol_update_mul {n : ℕ} (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :
    symbol (Function.update a i (x * y)) =
      symbol (Function.update a i x) + symbol (Function.update a i y) := by
  simp only [symbol]
  rw [← map_add, ofMul_update, ofMul_update, ofMul_update, ofMul_mul,
    MultilinearMap.map_update_add]

/-- The Steinberg relation: a symbol with two adjacent entries summing to `1` vanishes. -/
theorem symbol_eq_zero {n : ℕ} (a : Fin n → Fˣ) (i j : Fin n) (hij : (i : ℕ) + 1 = j)
    (h : (a i : F) + (a j : F) = 1) : symbol a = 0 := by
  simp only [symbol, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨a, i, j, hij, h, rfl⟩

/-- In the first two slots, the symbol is a Steinberg symbol. -/
theorem isSteinbergSymbol_symbol {m : ℕ} (a : Fin (m + 2) → Fˣ) :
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

theorem vec_two_eq (x y : Fˣ) :
    (![x, y] : Fin 2 → Fˣ) = Function.update (Function.update (fun _ ↦ 1) 0 x) 1 y := by
  ext i; fin_cases i <;> simp

theorem isSteinbergSymbol_symbol_two :
    IsSteinbergSymbol (fun x y : Fˣ ↦ (symbol ![x, y] : MilnorK F 2)) := by
  simp only [vec_two_eq]
  exact isSteinbergSymbol_symbol (m := 0) _

/-- `{x, -x} = 0` in `K₂ᴹ(F)`. -/
theorem symbol_neg_right (x : Fˣ) : (symbol ![x, -x] : MilnorK F 2) = 0 :=
  isSteinbergSymbol_symbol_two.neg_right x

/-- Symbols in `K₂ᴹ(F)` are antisymmetric: `{x, y} = -{y, x}`. -/
theorem symbol_antisymm (x y : Fˣ) : (symbol ![x, y] : MilnorK F 2) = -symbol ![y, x] :=
  isSteinbergSymbol_symbol_two.antisymm x y

/-- `{x, x} = {x, -1}` in `K₂ᴹ(F)`. -/
theorem symbol_self (x : Fˣ) : (symbol ![x, x] : MilnorK F 2) = symbol ![x, -1] :=
  isSteinbergSymbol_symbol_two.self_eq_neg_one x

/-- `{x, x}` is `2`-torsion in `K₂ᴹ(F)`. -/
theorem two_nsmul_symbol_self (x : Fˣ) : 2 • (symbol ![x, x] : MilnorK F 2) = 0 := by
  rw [symbol_self]; exact isSteinbergSymbol_symbol_two.two_nsmul_neg_one x

/-- The symbols generate `K_nᴹ(F)` as an abelian group. -/
theorem closure_range_symbol (n : ℕ) :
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
theorem milnorK_eq_zero_of_finite [Finite F] {n : ℕ} (hn : 2 ≤ n) (z : MilnorK F n) : z = 0 := by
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
theorem milnorK_two_eq_zero_of_finite [Finite F] (z : MilnorK F 2) : z = 0 :=
  milnorK_eq_zero_of_finite le_rfl z

theorem steinberg_zero : steinberg F 0 = ⊥ := by
  rw [steinberg, Submodule.span_eq_bot]
  rintro x ⟨a, i, _⟩; exact i.elim0

theorem steinberg_one : steinberg F 1 = ⊥ := by
  rw [steinberg, Submodule.span_eq_bot]
  rintro x ⟨a, i, j, hij, _⟩; omega

/-- **`K₀ᴹ(F) ≅ ℤ`**, sending the empty symbol to `1`. -/
theorem exists_milnorK_zero_equiv :
    ∃ e : MilnorK F 0 ≃+ ℤ, e (symbol ![]) = 1 := by
  refine ⟨((Submodule.quotEquivOfEqBot _ steinberg_zero).trans
    (PiTensorProduct.isEmptyEquiv (R := ℤ) (s := fun _ : Fin 0 ↦ Additive Fˣ) (Fin 0))).toAddEquiv, ?_⟩
  simp [symbol]

/-- **`K₁ᴹ(F) ≅ Fˣ`**, sending `{x}` to `x`. -/
theorem exists_milnorK_one_equiv :
    ∃ e : MilnorK F 1 ≃+ Additive Fˣ, ∀ x : Fˣ, e (symbol ![x]) = Additive.ofMul x := by
  refine ⟨((Submodule.quotEquivOfEqBot _ steinberg_one).trans
    (PiTensorProduct.subsingletonEquiv (R := ℤ) (s := fun _ : Fin 1 ↦ Additive Fˣ) (0 : Fin 1))).toAddEquiv, fun x ↦ ?_⟩
  simp [symbol]

end KTheoryExtra
