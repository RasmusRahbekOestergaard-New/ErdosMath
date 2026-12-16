import Mathlib
import Definitions.Def_E881_Basic

section
open Filter

namespace Erdos881

lemma IsSumOf.mono {A A' : Set ℕ} {k n : ℕ} (h : A ⊆ A') (hn : IsSumOf A k n) :
    IsSumOf A' k n := by
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨f, fun i => h (hf i), rfl⟩

end Erdos881
end

open Filter
open Erdos881
theorem solution {A A' : Set ℕ} {k : ℕ} (h : A ⊆ A')
    (hA : IsAsymptoticAddBasisOfOrder A k) : IsAsymptoticAddBasisOfOrder A' k :=
  Filter.Eventually.mono hA fun _ hn => IsSumOf.mono h hn
