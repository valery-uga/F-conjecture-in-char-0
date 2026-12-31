import ColorActive
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.Windows.Regular (Tags highLevel initialRate)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {p r i j : ℕ} {V : Type} [Fintype V]
  {π : V → PrimeOf Ground} {A : V → T.Active → Prop}

theorem ActiveControl.point (a : ActiveControl T p r i j π A) (pr : p ≤ r)
    (v : V) {z y : Pt Ground} (hz : z ∈ points p)
    (hy : Bdd omegaK (jump j a.atTime) y) (near : closePt (π v) (a.d v) y z) :
    mass T.wt (fun u => A v u ∧ T.colors u (sec z) ≠ 0 ∧
      T.colors u (sec y) ≠ T.colors u (sec z)) ≤ a.error v := by
  let b := fun t : Pt Ground => if t = z then y else t
  have hb : ∀ t ∈ points p, Bdd omegaK (jump j a.atTime) (b t) := by
    intro t ht
    unfold b
    split
    · exact hy
    exact ((mem_points _).mp ht).mono (pr.trans (a.low.trans ((jump j).grows _)))
  have hc : ∀ t ∈ points p, closePt (π v) (a.d v) (b t) t := by
    intro t _
    by_cases h : t = z
    · simpa [b,h] using near
    simp [b,h,closePt,(width_pos (π v) (a.d v)).le]
  refine le_trans (mass_mono T.wt_nn ?_) (a.move v b hb hc)
  rintro u ⟨ha,hn,ne⟩
  exact ⟨ha,z,hz,hn,by simpa [b] using ne⟩

namespace Colors
def Directed (T : Table Ground) (A : T.Active → Prop) (v : PrimeOf Ground)
    (m n : ℕ) (e : ℝ) : Prop :=
  ∀ x y : Pt Ground, shortPt omegaK n x → shortPt omegaK n y →
    boundedPt v x → boundedPt v y → closePt v m x y →
    mass T.wt (fun u => A u ∧ T.colors u (sec x) ≠ 0 ∧
      T.colors u (sec y) ≠ T.colors u (sec x)) ≤ e

theorem undirected {B : T.Active → Prop} {v : PrimeOf Ground} {m n : ℕ} {e : ℝ}
    (h : Directed T B v m n e) :
    CongruenceLaw v m omegaK n (Final.cut T.wt B) T.colors (e+e) := by
  intro x y sx sy bx by' c
  have rev : closePt v m y x := by
    unfold closePt
    rw [← neg_sub x.1 y.1,← neg_sub x.2 y.2,AbsoluteValue.map_neg,AbsoluteValue.map_neg]
    exact c
  rw [mass_cut]
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn (h x y sx sy bx by' c)
    (h y x sy sx by' bx rev))
  rintro u ⟨hu,ne⟩
  change T.colors u (sec x) ≠ T.colors u (sec y) at ne
  by_cases hx : T.colors u (sec x) = 0
  · exact Or.inr ⟨hu,fun hy => ne (hx.trans hy.symm),ne⟩
  exact Or.inl ⟨hu,hx,ne.symm⟩

#print axioms undirected
end Colors
end ConcreteF.Windows
