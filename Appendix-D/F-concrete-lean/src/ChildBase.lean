import ChildBaseGlue
import ChildBaseRay

/-!
# One witness for all short base dilations in the normalized child chart

For each fixed naming, only the two endpoint absence conditions on
nonconstant labels in the bounded linear plane are used.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Child.Witness

def swap01 : Paint := ⟨(Equiv.swap 1 2).trans (Equiv.swap 2 3),by decide⟩
def swap10 : Paint := ⟨Equiv.swap 1 3,by decide⟩

def rename (p q : Paint) : Paint :=
  ⟨p.val.trans q.val,by simp only [Equiv.trans_apply,p.property,q.property]⟩

variable {T : Table Ground} {m : Posn Ground} {u b d D : ℕ} {p : Paint} {i : T.Active}

theorem onZero (h : event T m D p i) : names T m D 0 1 (rename p swap01) i := by
  obtain ⟨x,y,z,clear⟩ := h
  unfold names
  simp only [map_zero,map_one,rename,Equiv.trans_apply,y,z,x]
  refine ⟨by decide,by decide,by decide,?_⟩
  intro R mem nonconst eq
  exact (clear R mem nonconst).1 (swap01.val.injective (eq.trans (by decide : (1:Fin 4) = swap01.val 2)))

theorem onOne (h : event T m D p i) : names T m D 1 0 (rename p swap10) i := by
  obtain ⟨x,y,z,clear⟩ := h
  unfold names
  simp only [map_zero,map_one,rename,Equiv.trans_apply,y,z,x]
  refine ⟨by decide,by decide,by decide,?_⟩
  intro R mem nonconst eq
  exact (clear R mem nonconst).2 (swap10.val.injective (eq.trans (by decide : (1:Fin 4) = swap10.val 3)))

theorem obtain_base (hu : 2048 ≤ u) (hb : u ≤ b) (hm : small omegaK b m)
    (hd : E (P b) ≤ d) (test : T.tests omegaK d)
    (size : (T.expand omegaK d).card ≤ 2*T.core.card) (p : Paint) :
    ∃ f : T.Point → ℝ, FiniteVec T f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ rootNorm T f ≤ 1 ∧
      mass T.wt (fun i => event T m (E (P b)) p i ∧ f (row T T.core i) < 1/(16*(u:ℝ)^4)) ≤ (u:ℝ)⁻¹/2 ∧
      ∀ (c : Ground) (r : Groundˣ), RatFunc.C c ∈ opSet omegaK b → RatFunc.C (r:Ground) ∈ opSet omegaK b →
        rootNorm T (shift T (m * base c r * m⁻¹) f - f) ≤ (b:ℝ)⁻¹ := by
  have hd' : 100 ≤ P b := (show 100 ≤ b by omega).trans (P.grows _)
  have h0 : RatFunc.C (0:Ground) ∈ opSet omegaK (P b) := by rw [map_zero]; exact opSet_zero _ _
  have h1 : RatFunc.C (1:Ground) ∈ opSet omegaK (P b) := by rw [map_one]; exact opSet_one _ _
  obtain ⟨f,fh,fr,fn,fd,fc⟩ := single hd' hd (hm.mono (P.grows _)) test size (rename p swap10) h1 h0
  obtain ⟨g,gh,gr,gn,gd,gc⟩ := single hd' hd (hm.mono (P.grows _)) test size (rename p swap01) h0 h1
  exact glue T m hu hb (w := omegaK) (f := f) (g := g) ⟨fh,fr,fn,fd⟩ ⟨gh,gr,gn,gd⟩
    (event T m (E (P b)) p) (fun i h => ⟨fc i (onOne h),gc i (onZero h)⟩)

#print axioms obtain_base
end ConcreteF.Child.Witness
