import FourSystem

/-! Build the indexed systems from the simultaneous tests without changing their values. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}

open LinearChild (Menu good active short)
variable {k : Menu p} {ok : good k}


theorem FourAt.pack (big : primeP ≤ x) (le : p+22 ≤ x)
    (z : FourAt T p x (jump (j+1415) x) k ok) :
    ∃ a : GroupPack T (observationTime p) x (j+1410) x (Colors.face k ok),
      mass T.wt (missed T k a (loss (observerLevel p))) ≤ loss (fine p) := by
  obtain ⟨f,g,hf,hg,miss⟩ := z
  have first : Family T f (fun i => turned 1 false i.val x (jump (j+1415) x))
      (Counts.error (observationTime p)/100) := by
    simpa only [turned,one_mul,inv_one,mul_one,Finset.image_id'] using hf
  obtain ⟨main,eq⟩ := build_system big (small.one _ _) first
  choose side eqs using fun i => build_system big (coord_small le k ok i) (hg i)
  have px : p ≤ x := by omega
  have named : NamedAt (Colors.face k ok) x :=
    ⟨short _ px,short _ px,short _ px⟩
  let a : GroupPack T (observationTime p) x (j+1410) x (Colors.face k ok) :=
    ⟨fun _ => named,main,side⟩
  refine ⟨a,(mass_mono T.wt_nn ?_).trans miss⟩
  rintro i ⟨on,no⟩
  refine ⟨on,?_⟩
  rintro ⟨l,lf,lg⟩
  refine no ⟨l,?_,?_⟩
  · change _ ≤ atCore T (main.f l) i
    rwa [eq]
  intro j
  change _ ≤ atCore T ((side j).f l) i
  rw [eqs]
  exact lg j

#print axioms FourAt.pack
end ConcreteF.Windows.Observe

