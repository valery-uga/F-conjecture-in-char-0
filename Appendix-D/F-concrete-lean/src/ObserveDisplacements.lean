import ObserveNumbers

/-! The two horizontal experiments on their normalized charts. -/
open scoped Classical
open RatFunc (C X)
open RationalSections.LabelHeight (sub sub_const sub_var)
open ConcreteF.Final ConcreteF.TriEnergy
noncomputable section
namespace ConcreteF.Windows.Observe.Horizontal
set_option maxHeartbeats 850000
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD


open RationalSections.Localization (placeNorm AllPlaces)
open ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ExplicitCurve (E)
variable {B m : ℕ} {v : AllPlaces Ground} {s : Ground} {star : Bool}

theorem geometry (star : Bool) (s : Ground) :
    test star s - X = (if star then poly 0 s (-s) else poly s (-s) 0) ∧
    left star s - 0 = (if star then poly 0 s 0 else poly 0 (-s) 0) ∧
    right star s - endpoint star = (if star then poly s (-s) 0 else poly 0 s (-s)) := by
  cases star <;> simp [test,left,right,endpoint,Fluct.hor,Fluct.nearT,Fluct.starO,
    Fluct.starX,Fluct.left,Fluct.right,poly] <;> constructor <;> ring_nf

def localBox (linear : Bool) (v : AllPlaces Ground) (B : ℕ) :=
  box linear v (E (E B)+1) ((B:ℝ)⁻¹/2)

theorem in_test (big : primeP ≤ B) (hv : v ∈ sites B)
    (g : Grid (E B) m) (j : Fin m) (star : Bool) :
    test star (g.value j) - X ∈ localBox star v B ∧
    test star (g.value j) - X ∈ localBox false v B ∧
    left star (g.value j) - 0 ∈ localBox false v B ∧
    right star (g.value j) - endpoint star ∈ localBox false v B := by
  obtain ⟨x,y,z⟩ := geometry star (g.value j)
  rw [x,y,z]
  have p := primeP_prime.pos.trans_le big
  have w : placeNorm v (g.value j) ≤ (B:ℝ)⁻¹/2 := by
    refine (g.tiny j v (Residual.FixedField.sites_mono (E.grows _) hv)).trans ?_
    have h : (2:ℝ)*B ≤ E B := by exact_mod_cast (width_cost big).2.1
    rw [show (B:ℝ)⁻¹/2 = (2*B:ℝ)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h
  have zero : C (0:Ground) ∈ opSet omegaK (E (E B)+1) := by rw [map_zero]; exact opSet_zero _ _
  have neg : C (-g.value j) ∈ opSet omegaK (E (E B)+1) := by rw [map_neg]; exact opSet_neg (g.depth j)
  have yes := opSet_mono _ (Nat.le_succ _) (g.depth j)
  have wn : placeNorm v (-g.value j) ≤ (B:ℝ)⁻¹/2 := by rwa [map_neg_eq_map]
  have wz : placeNorm v 0 ≤ (B:ℝ)⁻¹/2 := by rw [map_zero]; positivity
  have one : poly 0 (g.value j) (-g.value j) ∈ localBox star v B :=
    mem_box.mpr ⟨_,_,_,rfl,fun _ => rfl,zero,yes,neg,wz,w,wn⟩
  have one' : poly 0 (g.value j) (-g.value j) ∈ localBox false v B :=
    mem_box.mpr ⟨_,_,_,rfl,fun _ => rfl,zero,yes,neg,wz,w,wn⟩
  have two : poly (g.value j) (-g.value j) 0 ∈ localBox false v B :=
    mem_box.mpr ⟨_,_,_,rfl,by simp,yes,neg,zero,w,wn,wz⟩
  cases star
  · exact ⟨two,two,mem_box.mpr ⟨_,_,_,rfl,by simp,zero,neg,zero,wz,wn,wz⟩,one'⟩
  exact ⟨one,one',mem_box.mpr ⟨_,_,_,rfl,by simp,zero,yes,zero,wz,w,wz⟩,two⟩

#print axioms in_test
end ConcreteF.Windows.Observe.Horizontal
