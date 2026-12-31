import ObserveHResult

/-! Reuse a single profile selection under permutations of the active
colors. The averaging laws and the error budget are unchanged. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.Compactness
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {J : Type} [Fintype J]
    {D : J → Chart T} {U : Finset (Posn Ground)} {i N : ℕ} {s : Schedule N} {e : ℝ}

def painted (T : Table Ground) (p : Paint) : Table Ground :=
  { T with source := fun j => p.val ∘ T.source j }

theorem painted_core (core : Core T) (p : Paint) : Core (painted T p) :=
  ⟨fun g hg => Stars.paint_law (core.tests g hg) p,core.boundary,core.expand,core.size⟩

def Chart.painted (d : Chart T) (p : Paint) : Chart (Observe.painted T p) :=
  ⟨d.linear,d.starred,d.v,d.g,d.x,d.f,d.finite⟩

theorem Chart.painted_indicator (d : Chart T) (p : Paint) (j : Slot) :
    (d.painted p).indicator j = d.indicator (j.1,p.val.symm j.2) := by
  funext u
  change flag (p.val (T.read u (d.g (d.x j.1))) = j.2) = flag (T.read u (d.g (d.x j.1)) = p.val.symm j.2)
  rw [Equiv.eq_symm_apply]

def Profiles.painted (q : Profiles D s i e) (p : Paint) :
    Profiles (fun j => (D j).painted p) s i e := by
  refine ⟨q.lt,q.r,q.nn,q.sum,fun j => ⟨(q.p j).q,(q.p j).law,?_,?_⟩⟩
  · exact ⟨fun l h a b c => (q.p j).motion.1 l h a b c,(q.p j).motion.2⟩
  intro a ha t
  simp only [Chart.tuple,Chart.painted_indicator]
  exact (q.p j).stable a ha (t.1,p.val.symm t.2)

#print axioms Profiles.painted
end ConcreteF.Windows.Observe
