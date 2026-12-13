import Mathlib
import Definitions.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}

theorem Erdos910.Rudin.Plane.Inv.addPoint {st : St} (hI : Inv A B U r Ω st) {m : ℕ} (hm : st.pt m = none)
    {x y : ℝ} (hB : (stage U.k).φ (x, y) ∈ B) (hy : y ∈ heights U) (hyΩ : y ∈ Om Ω m)
    (hin : ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b)
    (hu : ∀ m' x', st.pt m' = some (x', y) → x' = x) :
    Inv A B U r Ω ⟨st.L, Function.update st.pt m (some (x, y))⟩ ∧
      Rel st ⟨st.L, Function.update st.pt m (some (x, y))⟩ := by sorry
