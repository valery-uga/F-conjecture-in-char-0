import ObserveLineParam
/-! A uniform bound for the three interpolation coefficients at all places. -/
open scoped Classical
open ConcreteF.CRT ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy.Signed
open RationalSections RationalSections.LabelHeight
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {x : ℕ} {a b c : Ground}
variable {m d : ℕ} {A : Type} {v : AllPlaces Ground} {s : ℕ}
    {u y z : A → Ground} {linear starred : Bool}

open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy
variable {N : ℕ}
variable {T : Table Ground} {g : Posn Ground} {f : T.Point → ℝ} {δ : ℝ}
variable {B : ℕ} {h l : RatFunc Ground}

def lineDepth (B : ℕ) := E (E B) + 2

theorem perturb (big : primeP ≤ B) (hv : v ∈ sites B)
    (one : Anchor linear B h) (two : Anchor linear B l) (starred : Bool) :
    ∃ u, u ∈ box linear v (lineDepth B) (E B:ℝ)⁻¹ ∧
      General linear starred (lineDepth B) (l-h+u) ∧
      l-h+u ∈ box linear v (lineDepth B) (2*scalarBound B+1) := by
  obtain ⟨a,b,c,rfl,li,ha,hb,hc⟩ := one
  obtain ⟨p,q,r,rfl,lj,hp,hq,hr⟩ := two
  obtain ⟨t,st,tiny,na,nb,nc⟩ := line_offset big (p-a) (q-b) (r-c)
  let z := if linear then (0:Ground) else t
  have z0 (e : linear = true) : z = 0 := by simp [z,e]
  have sz : C z ∈ opSet omegaK (E (E B)) := by
    unfold z
    split
    · rw [map_zero]; exact opSet_zero _ _
    exact st
  have tz : placeNorm v z ≤ (E B:ℝ)⁻¹ := by
    unfold z
    split
    · rw [map_zero]; positivity
    exact tiny v hv
  have ee : B ≤ E (E B) := (E.grows _).trans (E.grows _)
  have up : E (E B) ≤ lineDepth B := Nat.le_add_right _ _
  have eq : poly p q r - poly a b c + poly z t t =
      poly (p-a+z) (q-b+t) (r-c+t) := by
    simp only [poly,map_add,map_sub]
    ring
  have dep (x y u : Ground) (hx : C x ∈ opSet omegaK B)
      (hy : C y ∈ opSet omegaK B) (hu : C u ∈ opSet omegaK (E (E B))) :
      C (x-y+u) ∈ opSet omegaK (lineDepth B) := by
    rw [map_add,map_sub]
    exact opSet_add (opSet_sub (opSet_mono _ ee hx) (opSet_mono _ ee hy))
      (opSet_mono _ (Nat.le_succ _) hu)
  have width (x y u : Ground) (hx : C x ∈ opSet omegaK B)
      (hy : C y ∈ opSet omegaK B) (hu : placeNorm v u ≤ (E B:ℝ)⁻¹) :
      placeNorm v (x-y+u) ≤ 2*scalarBound B+1 := by
    refine ((placeNorm v).add_le _ _).trans (add_le_add ?_ (hu.trans (LinearChild.top (big.trans (E.grows _)))))
    exact (map_sub_le_add _ _ _).trans ((add_le_add (ground_at big hx v)
      (ground_at big hy v)).trans_eq (two_mul _).symm)
  have lead (e : linear = true) : p-a+z = 0 := by rw [li e,lj e,z0 e]; ring
  refine ⟨poly z t t,mem_box.mpr ⟨_,_,_,rfl,z0,opSet_mono _ up sz,opSet_mono _ up st,
    opSet_mono _ up st,tz,tiny v hv,tiny v hv⟩,?_,?_⟩
  · exact ⟨_,_,_,eq,⟨⟨dep _ _ _ hp ha sz,dep _ _ _ hq hb st,dep _ _ _ hr hc st⟩,
      fun e => ⟨lead e,nb⟩,fun e => by simpa [z,e] using na,fun _ => ⟨nb,nc⟩⟩⟩
  exact mem_box.mpr ⟨_,_,_,eq,lead,dep _ _ _ hp ha sz,dep _ _ _ hq hb st,dep _ _ _ hr hc st,
    width _ _ _ hp ha tz,width _ _ _ hq hb (tiny v hv),width _ _ _ hr hc (tiny v hv)⟩

#print axioms perturb
end ConcreteF.Windows.Observe
