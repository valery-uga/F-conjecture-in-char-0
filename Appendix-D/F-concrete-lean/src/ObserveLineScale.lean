import ObservePerturb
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
variable {t u : Ground} {r R : ℝ}

theorem general_scale (g : General linear starred d h) (nt : t ≠ 0)
    (st : C t ∈ opSet omegaK d) : General linear starred (d+1) (C t*h) := by
  obtain ⟨a,b,c,rfl,dir⟩ := g
  obtain ⟨ha,hb,hc⟩ := dir.depth
  refine ⟨t*a,t*b,t*c,?_,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  · simp only [poly,map_mul]; ring
  · rw [map_mul]; exact opSet_mul st ha
  · rw [map_mul]; exact opSet_mul st hb
  · rw [map_mul]; exact opSet_mul st hc
  · intro e
    exact ⟨by rw [(dir.line e).1,mul_zero],mul_ne_zero nt (dir.line e).2⟩
  · exact fun e => mul_ne_zero nt (dir.quad e)
  exact fun e => ⟨mul_ne_zero nt (dir.star e).1,mul_ne_zero nt (dir.star e).2⟩

theorem box_scale (g : h ∈ box linear v d R) (st : C t ∈ opSet omegaK d)
    (tiny : placeNorm v t ≤ r) : C t*h ∈ box linear v (d+1) (r*R) := by
  obtain ⟨a,b,c,rfl,lin,ha,hb,hc,pa,pb,pc⟩ := mem_box.mp g
  have mul (z) (p : placeNorm v z ≤ R) : placeNorm v (t*z) ≤ r*R := by
    rw [map_mul]
    exact mul_le_mul tiny p ((placeNorm v).nonneg _) (((placeNorm v).nonneg _).trans tiny)
  refine mem_box.mpr ⟨t*a,t*b,t*c,?_,fun e => by rw [lin e,mul_zero],
    by rw [map_mul]; exact opSet_mul st ha,by rw [map_mul]; exact opSet_mul st hb,
    by rw [map_mul]; exact opSet_mul st hc,mul _ pa,mul _ pb,mul _ pc⟩
  simp only [poly,map_mul]; ring

theorem general_up (g : General linear starred d h) (le : d ≤ x) : General linear starred x h := by
  obtain ⟨a,b,c,eq,dir⟩ := g
  obtain ⟨ha,hb,hc⟩ := dir.depth
  exact ⟨a,b,c,eq,⟨⟨opSet_mono _ le ha,opSet_mono _ le hb,opSet_mono _ le hc⟩,
    dir.line,dir.quad,dir.star⟩⟩

#print axioms general_scale
end ConcreteF.Windows.Observe
