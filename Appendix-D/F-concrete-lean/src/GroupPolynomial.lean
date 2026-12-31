import GroupRepresent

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
variable {d b : ℕ} {g : Posn Ground} {v : AllPlaces Ground} {l : RatFunc Ground} {ρ : ℝ}

def Normalizes (v : AllPlaces Ground) (d : ℕ) (g : Posn Ground) :=
  ∃ (s : Groundˣ) (t r : Ground) (u : RatFunc Ground),
    (∀ x, g x = u + C r * sub s t x) ∧ C s.val ∈ opSet omegaK d ∧ C t ∈ opSet omegaK d ∧
    C r ∈ opSet omegaK d ∧ placeNorm v s.val ≤ 2 ∧ placeNorm v t ≤ 1 ∧ placeNorm v r ≤ 2

theorem normalize (hg : small omegaK d g)
    {linear star : Bool} (h : ChartMotion (placeNorm v) ρ linear star g) (le : ρ ≤ 1) :
    Normalizes v d g := by
  obtain ⟨s,t,r,a,b,c,rfl,_,_,hs,ht,hr,_⟩ := h.data
  obtain ⟨p,q,w,_⟩ := params hg
  exact ⟨s,t,r.val,poly a b c,fun _ => rfl,p,q,w,near_two _ hs le,ht.trans le,near_two _ hr le⟩

theorem Normalizes.conjugate (h : Normalizes v d g) (db : d ≤ b)
    (hl : l ∈ box false v b ρ) :
    g*translation l*g⁻¹ ∈ (box false v (b+16) (100*ρ)).image translation := by
  obtain ⟨s,t,r,u,eq,hs,ht,hr,ns,nt,nr⟩ := h
  obtain ⟨a,c,z,rfl,_,ha,hc,hz,pa,pc,pz⟩ := mem_box.mp hl
  have nn := ((placeNorm v).nonneg _).trans pa
  have close : placeNorm v r * (6*ρ) ≤ 100*ρ :=
    (mul_le_mul_of_nonneg_right nr (by positivity : 0 ≤ 6*ρ)).trans (by linarith only [nn])
  have hit := in_box ns nt pa pc pz (linear:=false) (by simp) close ha hc hz
    (opSet_mono _ db hs) (opSet_mono _ db ht) (opSet_mono _ db hr)
  refine Finset.mem_image.mpr ⟨_,box_mono (by omega : b+5 ≤ b+16) le_rfl hit,?_⟩
  symm
  apply mul_inv_eq_iff_eq_mul.mpr
  ext1 x
  simp only [Equiv.Perm.mul_apply,translation_apply,eq,map_add]
  ring

#print axioms Normalizes.conjugate
end ConcreteF.Windows.Observe
