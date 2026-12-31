import LinearCommon

/-!
# Decomposing an arbitrary linear shift

The constant direction and the difference of two marks with
unequal slopes form a basis. The scalar coordinates are chosen
after the chart, with one common depth and one width adjustment.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Windows
open ConcreteF.SecondChart (Bdd sec Good gT)
open ConcreteF.JointWindow (UnitVector Across)
open ConcreteF.TriEnergy.Signed (Places)
open RatFunc (C)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 950000
set_option maxRecDepth 4100
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {f : T.Point → ℝ} {u d D : ℕ}
    {x y z : Pt Ground} {h : RatFunc Ground} {S : Places} {η v : ℝ}

theorem coordinates (hy : Bdd omegaK u y) (hz : Bdd omegaK u z) (ne : z.1 ≠ y.1)
    (linh : isSection h) (short : h ∈ opSet omegaK u) :
    ∃ a b : Ground, C a ∈ opSet omegaK (u+8) ∧ C b ∈ opSet omegaK (u+8) ∧
      C a*1 + C b*(sec z-sec y) = h := by
  obtain ⟨s,t,rfl⟩ := linh
  obtain ⟨hs,ht⟩ := Row.lin_depth short
  let b := s/(z.1-y.1)
  have e : b*(z.1-y.1) = s := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have hb : C b ∈ opSet omegaK (u+6) := by
    unfold b
    rw [map_div₀,map_sub]
    exact opSet_div hs (opSet_mono _ (by omega) (opSet_sub hz.1 hy.1))
  refine ⟨t-b*(z.2-y.2),b,?_,opSet_mono _ (by omega) hb,?_⟩
  · rw [map_sub,map_mul,map_sub]
    exact opSet_sub (opSet_mono _ (by omega) ht)
      (opSet_mul hb (opSet_mono _ (by omega) (opSet_sub hz.2 hy.2)))
  have m := congrArg C e
  simp only [map_mul,map_sub] at m
  simp only [sec,lin,map_sub,map_mul]
  linear_combination RatFunc.X * m

theorem scalar (big : primeP ≤ d) (room : d+5 ≤ D) {a : Ground}
    (ha : C a ∈ opSet omegaK (d+4))
    (move : Across T f (Row.motion h) S v (D+1) η) :
    Across T f (Row.motion (C a*h)) S (TriEnergy.Pencil.shrink d v) D η := by
  intro s hs
  have e : Row.motion (C a*h) s = Row.motion h (s*a) := by
    rw [Row.motion,Row.motion,map_mul,mul_assoc]
  rw [e]
  exact move _ (TriEnergy.Pencil.shift_parameter big room ha hs)

theorem shift_left (a : Posn Ground) (h : a = 1) :
    a 1-a 0 = 1 := by rw [h]; simp

theorem shift_right (h : Good x y z) :
    gT h 1-gT h 0 = sec z-sec y := by rw [SecondChart.gT_one,SecondChart.gT_zero]

#print axioms coordinates
#print axioms scalar
end ConcreteF.LinearChild
