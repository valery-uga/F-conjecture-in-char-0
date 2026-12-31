import ObserveParentGrid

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
variable {N i M n H K : ℕ} {e a L : ℝ} {s : Schedule N}
    {T : Table Ground} {J : Type} [Fintype J] {D : J → Chart T}
    {U : Finset (Posn Ground)}

open RationalSections.Compactness (Paint)
variable {F : J → Chart T}
open ConcreteF.SecondChart
open RationalSections.LabelHeight
variable {d : J → Face}

theorem Children.near (c : Children D d s i e U) (b : Precision s i m n M e L)
    (g : Grid (E (s.B (i+1))) M) (l : Fin M) (j : J) (k : Fin 3) :
    Face.change (g.value l) k ∈ (c.sub k j).tests s i := by
  have v := ((c.avg k).p j).motion.2 i (c.avg k).lt
  have w : placeNorm (c.sub k j).v (g.value l) ≤ (s.B (i+1):ℝ)⁻¹/2 := by
    have big := s.big (i+1)
    have pp := primeP_prime.pos.trans_le big
    refine (g.tiny l _ (Residual.FixedField.sites_mono (E.grows _) v.2.1)).trans ?_
    have h : (2:ℝ)*s.B (i+1) ≤ E (s.B (i+1)) := by exact_mod_cast (width_cost big).2.1
    rw [show (s.B (i+1):ℝ)⁻¹/2 = (2*s.B (i+1):ℝ)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h
  apply inside (c.avg k) b j
  have mem (t u : Ground) (ht : C t ∈ opSet omegaK (E (E (s.B (i+1)))+1))
      (hu : C u ∈ opSet omegaK (E (E (s.B (i+1)))+1))
      (nt : placeNorm (c.sub k j).v t ≤ (s.B (i+1):ℝ)⁻¹/2)
      (nu : placeNorm (c.sub k j).v u ≤ (s.B (i+1):ℝ)⁻¹/2) :
      C t*X+C u ∈ localBox (c.sub k j).linear (c.sub k j).v (s.B (i+1)) :=
    mem_box.mpr ⟨0,t,u,by simp [poly],fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,
      ht,hu,by rw [map_zero]; positivity,nt,nu⟩
  have z : C (0:Ground) ∈ opSet omegaK (E (E (s.B (i+1)))+1) := by rw [map_zero]; exact opSet_zero _ _
  have nz : placeNorm (c.sub k j).v 0 ≤ (s.B (i+1):ℝ)⁻¹/2 := by rw [map_zero]; positivity
  have y := opSet_mono _ (Nat.le_succ _) (g.depth l)
  have a := mem _ _ z y nz w
  have t := mem _ _ y z w nz
  have neg := mem (-g.value l) 0 (by rw [map_neg]; exact opSet_neg (g.depth l)) z
    (by rwa [map_neg_eq_map]) nz
  simp only [map_zero,zero_mul,zero_add,add_zero] at a t neg
  fin_cases k
  · exact a
  · exact neg
  exact t

#print axioms Children.near
end ConcreteF.Windows.Observe.Horizontal
