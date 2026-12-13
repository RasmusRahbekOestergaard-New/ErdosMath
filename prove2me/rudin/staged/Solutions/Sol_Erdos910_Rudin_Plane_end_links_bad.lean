import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution (k : ℕ) : (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link 0) ∧
    (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by
  have key : ∀ {x y z : E}, x ∈ Q.bad → z ∈ Q.bad → (Q.Γ k).IsType x y z →
      (∃ w ∈ Q.bad, w ∈ (Q.Γ k).link 0) ∧
        (∃ w ∈ Q.bad, w ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by
    intro x y z hx hz ht
    rcases ht.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨⟨x, hx, interior_subset h0⟩, ⟨z, hz, interior_subset h1⟩⟩
    · exact ⟨⟨z, hz, interior_subset h0⟩, ⟨x, hx, interior_subset h1⟩⟩
  have ha : Q.a ∈ Q.bad := Or.inl rfl
  have hb : Q.b ∈ Q.bad := Or.inr (Or.inl rfl)
  have hc : Q.c ∈ Q.bad := Or.inr (Or.inr rfl)
  have h := Q.type k
  unfold CycType at h
  split at h
  · exact key ha hc h
  · exact key hb ha h
  · exact key hc hb h
