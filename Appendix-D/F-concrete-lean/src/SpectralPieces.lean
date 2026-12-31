import SpectralDefs

/-! # Operators indexed by subsets of the places, Note F §6 -/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {G A S : Type*} [CommGroup G] [Fintype A] [Fintype S]
    (q : S → A → ℝ) (x : S → A → G)

def W (L : Finset S) : Op G :=
  (∏ v ∈ L, (1-R (q v) (x v))) * K q x L

def B (v₀ v : S) : Op G :=
  W q x {v} + if v = v₀ then W q x ∅ else 0

def Bcut (v₀ : S) (C : S → Bool) : Op G :=
  ∑ v, if C v then B q x v₀ v else 0

theorem Bcut_empty (v₀ : S) : Bcut q x v₀ (fun _ => false) = 0 := by simp [Bcut]

theorem Bcut_single (v₀ v : S) :
    Bcut q x v₀ (fun j => decide (v = j)) = B q x v₀ v := by simp [Bcut]

end ConcreteF.TriEnergy.Spectral
