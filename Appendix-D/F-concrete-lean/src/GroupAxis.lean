import GroupBase

/-! Conjugation of the polynomial translation group. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.LabelHeight (sub sub_const sub_var)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.JointWindow (Layers)
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (clipSize)
open LinearChild (loss)
open ExplicitCurve (E)
variable {I : Type} {Y : I → Finset (Posn Ground)} {D : I → AllPlaces Ground}
variable {d : ℕ} {R : Ground → Posn Ground}

def axisSet (R : Ground → Posn Ground) (v : AllPlaces Ground) (b : ℕ) (ρ : ℝ) :=
  (Signed.addWin {v} ρ b).image R

def Scaled (R : Ground → Posn Ground) (v : AllPlaces Ground) (d : ℕ) (g : Posn Ground) :=
  ∃ a : Ground, C a ∈ opSet omegaK d ∧ placeNorm v a ≤ 100 ∧
    ∀ t, g*R t = R (a*t)*g

def axisLayers (zero : R 0 = 1) (add : ∀ a b, R (a+b) = R a * R b)
    (good : ∀ i, ∀ g ∈ Y i, Scaled R (D i) d g) : Layers I Y d where
  sets i := axisSet R (D i)
  one i b z hz := Finset.mem_image.mpr ⟨0,Signed.mem_addWin.mpr
    ⟨by rw [map_zero]; exact opSet_zero _ _,fun _ _ => by rw [map_zero]; exact hz.le⟩,zero⟩
  mono i _ _ _ _ h l := by
    refine Finset.image_mono _ ?_
    intro a ha
    obtain ⟨p,q⟩ := Signed.mem_addWin.mp ha
    exact Signed.mem_addWin.mpr ⟨opSet_mono _ h p,fun v hv => (q v hv).trans l⟩
  mul i b z _ hz a ha x hx := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ms,ns⟩ := Signed.mem_addWin.mp hs
    obtain ⟨mt,nt⟩ := Signed.mem_addWin.mp ht
    refine Finset.mem_image.mpr ⟨t+s,Signed.mem_addWin.mpr ⟨?_,?_⟩,add _ _⟩
    · rw [map_add]; exact opSet_mono _ (by omega) (opSet_add mt ms)
    intro v hv
    exact ((placeNorm v).add_le _ _).trans ((add_le_add (nt v hv) (ns v hv)).trans (by linarith only [hz]))
  conj i b z db _ a ha g hg := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨mt,nt⟩ := Signed.mem_addWin.mp ht
    obtain ⟨s,ms,ns,eq⟩ := good i g hg
    refine Finset.mem_image.mpr ⟨s*t,Signed.mem_addWin.mpr ⟨?_,?_⟩,by rw [eq,mul_inv_cancel_right]⟩
    · rw [map_mul]; exact opSet_mono _ (by omega) (opSet_mul (opSet_mono _ db ms) mt)
    intro v hv
    rw [Finset.mem_singleton.mp hv,map_mul]
    exact mul_le_mul ns (nt _ (Finset.mem_singleton_self _)) ((placeNorm _).nonneg _) (by norm_num)

#print axioms axisLayers
end ConcreteF.Windows.Observe
