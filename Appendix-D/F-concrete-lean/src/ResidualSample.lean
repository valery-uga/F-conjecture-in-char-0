import ResidualRounded

/-!
# Turning cell probabilities into exact scalar laws

The finite range is required only on a set of full measure. In the
joint assertion, representatives are chosen from this set. This lets
later displacements depend on the same two representatives before
averaging in the exponent.
-/

open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X Y k G : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

def Atomic (μ : Measure X) (r : X → Y) (q : Law Y) :=
  ∀ f : Y → ℝ, q.eval f = ∫ x, f (r x) ∂μ

def Fibers (r : X → Y) := ∀ i, MeasurableSet {x | r x = i}

def coeff (μ : Measure X) (r : X → Y) (S : Finset Y) (a : ↥S) :=
  μ.real {x | r x = a.val}

omit [IsProbabilityMeasure μ] in
theorem coeff_nonneg (μ : Measure X) (r : X → Y) (S : Finset Y) (a : ↥S) :
    0 ≤ coeff μ r S a := measureReal_nonneg

theorem sample_eq {r : X → Y} {S : Finset Y} (hr : Fibers r)
    (hs : ∀ᵐ x ∂μ, r x ∈ S) (f : Y → ℝ) :
    wgt (coeff μ r S) (fun a => f a.val) = ∫ x, f (r x) ∂μ := by
  let D (a : ↥S) := {x | r x = a.val}
  let g (a : ↥S) := (D a).indicator (fun _ => f a.val)
  have good (a : ↥S) : Integrable (g a) μ :=
    (integrable_const _).indicator (hr _)
  have calcg (a : ↥S) : ∫ x, g a x ∂μ = coeff μ r S a * f a.val := by
    unfold g D coeff
    rw [integral_indicator (hr _), setIntegral_const, smul_eq_mul]
  have summ : (fun x => ∑ a : ↥S, g a x) =ᵐ[μ] fun x => f (r x) := by
    filter_upwards [hs] with x hx
    let a : ↥S := ⟨_,hx⟩
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · exact indicator_of_mem (show x ∈ D a from rfl) _
    intro b _ ne
    exact indicator_of_notMem (show x ∉ D b from fun eq => ne (Subtype.ext (Eq.symm eq))) _
  rw [← integral_congr_ae summ, integral_finsetSum _ (fun a _ => good a)]
  exact Finset.sum_congr rfl fun a _ => (calcg a).symm

theorem coeff_law {r : X → Y} {S : Finset Y} (hr : Fibers r)
    (hs : ∀ᵐ x ∂μ, r x ∈ S) : IsLaw (coeff μ r S) := by
  refine ⟨coeff_nonneg _ _ _,?_⟩
  simpa only [wgt,mul_one,integral_const,probReal_univ,one_smul] using
    sample_eq hr hs (fun _ => 1)

def fromFibers {r : X → Y} {S : Finset Y} (hr : Fibers r)
    (hs : ∀ᵐ x ∂μ, r x ∈ S) : Law Y := Law.pack _ (coeff_law hr hs) Subtype.val

theorem fromFibers_atomic {r : X → Y} {S : Finset Y} (hr : Fibers r)
    (hs : ∀ᵐ x ∂μ, r x ∈ S) : Atomic μ r (fromFibers hr hs) := sample_eq hr hs

theorem finite_image_law {D : Set X} (hd : ∀ᵐ x ∂μ, x ∈ D)
    {r : X → Y} (hr : Fibers r) (fin : (r '' D).Finite) :
    ∃ p : Law Y, Atomic μ r p ∧ ∀ i, p.point i ∈ r '' D := by
  let S := fin.toFinset
  have hs : ∀ᵐ x ∂μ, r x ∈ S := hd.mono fun x hx =>
    fin.mem_toFinset.mpr ⟨x,hx,rfl⟩
  exact ⟨fromFibers hr hs,fromFibers_atomic hr hs,
    fun i => fin.mem_toFinset.mp (show (i : ↥S).val ∈ S from i.property)⟩

variable [Field k] {z : k} {e : ℕ} {t : ℝ}

omit [MeasurableSpace X] in
theorem short_finite {D : Set X} {r : X → k}
    (hr : ∀ x ∈ D, RatFunc.C (r x) ∈ opSet z e) : (r '' D).Finite := by
  refine ((opSet z e).finite_toSet.preimage RatFunc.C_injective.injOn).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hr x hx

theorem scalar_exists {D : Set X} (hd : ∀ᵐ x ∂μ, x ∈ D)
    {r : X → k} (hr : Fibers r) (small : ∀ x ∈ D, RatFunc.C (r x) ∈ opSet z e)
    (atom : ∀ y, μ.real {x | r x = y} ≤ t) :
    ∃ q : ScalarLaw z e t, Atomic μ r (scalar q) := by
  have fin := short_finite small
  let S := fin.toFinset
  have hs : ∀ᵐ x ∂μ, r x ∈ S := hd.mono fun x hx =>
    fin.mem_toFinset.mpr ⟨x,hx,rfl⟩
  have tiny (i : ↥S) : RatFunc.C i.val ∈ opSet z e := by
    obtain ⟨x,hx,eq⟩ := fin.mem_toFinset.mp i.property
    rw [← eq]
    exact small x hx
  exact ⟨⟨S,coeff μ r S,coeff_law hr hs,fun _ => atom _,tiny⟩,sample_eq hr hs⟩

variable [Fintype G]
theorem fibers_pi {r : G → X → Y} (hr : ∀ i, Fibers (r i)) :
    Fibers (fun x i => r i x) := by
  intro y
  rw [show {x | (fun i => r i x) = y} = ⋂ i, {x | r i x = y i} by ext; simp [funext_iff]]
  exact MeasurableSet.iInter (fun i => hr i (y i))

omit [MeasurableSpace X] in
theorem finite_joint {D : Set X} {r : G → X → k}
    (small : ∀ g x, x ∈ D → RatFunc.C (r g x) ∈ opSet z e) :
    ((fun x g => r g x) '' D).Finite := by
  have finite : ∀ g, (r g '' D).Finite := fun g => short_finite (small g)
  let _ : ∀ g, Fintype ↥(r g '' D) := fun g => (finite g).fintype
  refine (Set.finite_range (fun a : ∀ g, ↥(r g '' D) => fun g => (a g).val)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨fun g => ⟨r g x, x,hx,rfl⟩,rfl⟩

theorem rounded_joint {D : Set X} (hd : ∀ᵐ x ∂μ, x ∈ D)
    {r : G → X → k} (hr : ∀ g, Fibers (r g))
    (small : ∀ g x, x ∈ D → RatFunc.C (r g x) ∈ opSet z e)
    (atom : ∀ g y, μ.real {x | r g x = y} ≤ t) :
    ∃ (p : Law ↥D) (q : G → ScalarLaw z e t), Coupled q p (fun x g => r g x.val) ∧
      ∀ g, Atomic μ (r g) (scalar (q g)) := by
  obtain ⟨joint,hj,rangej⟩ := finite_image_law hd (fibers_pi hr) (finite_joint small)
  have rep (i : joint.idx) : ∃ x : ↥D, (fun g => r g x.val) = joint.point i := by
    obtain ⟨x,hx,eq⟩ := rangej i
    exact ⟨⟨x,hx⟩,eq⟩
  choose pick same using rep
  choose q hq using fun g => scalar_exists hd (hr g) (small g) (atom g)
  refine ⟨Law.pack _ joint.valid pick,q,?_,hq⟩
  intro g F
  have b := (hq g F).trans (hj (fun y => F (y g))).symm
  exact b.trans (wgt_congr _ fun i => congrArg F (congrFun (same i).symm g))

#print axioms finite_image_law
#print axioms rounded_joint
end ConcreteF.TriEnergy.Residual
