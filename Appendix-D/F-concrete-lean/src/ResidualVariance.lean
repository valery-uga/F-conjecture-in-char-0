import ResidualQuadratic

/-!
# Exact cyclic variance identity

For a probability A on the finite exponent group, the difference
Q(U) - Q(AU) is the mean squared distance from the A-translates of U
to AU. Smoothing U by another law contracts these distances. This
avoids approximating a signed quadratic form at an endpoint.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {k G I : Type} [Field k] [CommGroup G] [Fintype G] [Fintype I]
variable (T : Table k) (m c : I → k)
variable {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)

def distSq (T : Table k) (w : I → ℝ) (m c : I → k) (f : Vectors T I)
    (U V : Profile G k) : ℝ :=
  𝔼 g, familySq T w (readLaw T m c (U g) f - readLaw T m c (V g) f)

omit [Fintype G] [Fintype I] in
theorem read_smooth (f : Vectors T I) (r : Law G) (U : Profile G k) (g : G) :
    readLaw T m c (smooth r U g) f =
      familyMix T r.p (fun a => readLaw T m c (U (r.point a*g)) f) :=
  read_bind T m c _ _ _

omit [Fintype I] [Fintype G] in
theorem read_comm (f : Vectors T I) (r s : Law G) (U : Profile G k) (g : G) :
    readLaw T m c (smooth r (smooth s U) g) f =
      readLaw T m c (smooth s (smooth r U) g) f := by
  simp only [read_smooth]
  funext i
  change mix T r.p (fun a => mix T s.p (fun b =>
    readLaw T m c (U (s.point b * (r.point a*g))) f i)) =
    mix T s.p (fun b => mix T r.p (fun a =>
      readLaw T m c (U (r.point a * (s.point b*g))) f i))
  rw [mix_comm T r.p s.p (fun a b =>
    readLaw T m c (U (s.point b * (r.point a*g))) f i)]
  simp only [mul_left_comm]

omit [Fintype I] [Fintype G] in
theorem read_rotate (f : Vectors T I) (r : Law G) (a : G) (U : Profile G k) (g : G) :
    readLaw T m c (rotate a (smooth r U) g) f =
      readLaw T m c (smooth r (rotate a U) g) f := by
  simp only [rotate,read_smooth,mul_left_comm]

include hf hw in
theorem distSq_smooth (r : Law G) (U V : Profile G k) :
    distSq T w m c f (smooth r U) (smooth r V) ≤ distSq T w m c f U V := by
  let X := fun g => readLaw T m c (U g) f - readLaw T m c (V g) f
  have rot (a : G) : (𝔼 g, familySq T w (X (a*g))) = distSq T w m c f U V :=
    Fintype.expect_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  have bound (g : G) :
      familySq T w (readLaw T m c (smooth r U g) f - readLaw T m c (smooth r V g) f) ≤
        r.eval (fun a => familySq T w (X (a*g))) := by
    have eq : readLaw T m c (smooth r U g) f - readLaw T m c (smooth r V g) f =
        familyMix T r.p (fun a => X (r.point a*g)) := by
      rw [read_smooth,read_smooth]
      funext i
      exact (mix_sub T r.p (fun a => readLaw T m c (U (r.point a*g)) f i)
        (fun a => readLaw T m c (V (r.point a*g)) f i)).symm
    rw [eq]
    exact familySq_mix_le T w hw r.valid fun _ i =>
      (read_finite T m c hf _ i).sub (read_finite T m c hf _ i)
  apply (expect_mono bound).trans
  rw [Law.swap_mean r (fun g a => familySq T w (X (a*g)))]
  exact r.le fun a => (rot a).le

include hf in
theorem variance (r : Law G) (U : Profile G k) :
    r.eval (fun a => distSq T w m c f (rotate a U) (smooth r U)) =
      cost T w m c f U - cost T w m c f (smooth r U) := by
  let V := smooth r U
  let Y := fun g => readLaw T m c (V g) f
  let X := fun a g => readLaw T m c (U (a*g)) f
  have eq (g : G) : r.eval (fun a => familySq T w (X a g - Y g)) =
      r.eval (fun a => familySq T w (X a g)) - familySq T w (Y g) := by
    have sub (a : G) := familySq_sub T w (read_finite T m c hf (U (a*g)))
      (read_finite T m c hf (V g))
    have same : r.eval (fun a => familyPair T w (X a g) (Y g)) = familySq T w (Y g) := by
      rw [← familyPair_self]
      conv_rhs => lhs; rw [show Y g = familyMix T r.p (fun a => X (r.point a) g)
        from read_smooth T m c f r U g]
      exact (familyPair_mix_left T w r.p
        (V := fun a => X (r.point a) g) (fun _ => read_finite T m c hf _) (Y g)).symm
    have step (a : G) : familySq T w (X a g - Y g) =
        familySq T w (X a g) + familySq T w (Y g) - 2 * familyPair T w (X a g) (Y g) := sub a
    simp only [step, Law.sub, Law.add, Law.smul, same,r.const]
    ring
  change r.eval (fun a => 𝔼 g, familySq T w (X a g - Y g)) = _
  rw [← Law.swap_mean r (fun g a => familySq T w (X a g - Y g))]
  simp only [eq,Finset.expect_sub_distrib]
  rw [Law.swap_mean r (fun g a => familySq T w (X a g))]
  have rot (a : G) : (𝔼 g, familySq T w (X a g)) = cost T w m c f U :=
    cost_rotate T m c w a U
  simp only [rot,r.const]
  rfl

include hf hw in
theorem dissipation (r s : Law G) (U : Profile G k) :
    cost T w m c f (smooth s U) - cost T w m c f (smooth r (smooth s U)) ≤
      cost T w m c f U - cost T w m c f (smooth r U) := by
  rw [← variance T m c hf w,← variance T m c hf w]
  apply Law.mono
  intro a
  have eq : distSq T w m c f (rotate a (smooth s U)) (smooth r (smooth s U)) =
      distSq T w m c f (smooth s (rotate a U)) (smooth s (smooth r U)) := by
    unfold distSq
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [read_rotate T m c f s a U g,read_comm T m c f r s]
  rw [eq]
  exact distSq_smooth T m c hf w hw _ _ _

include hf hw in
theorem smooth_comm_bound (r s : Law G) (U : Profile G k) :
    cost T w m c f (smooth r (smooth s U)) ≤ cost T w m c f (smooth r U) := by
  have eq : cost T w m c f (smooth r (smooth s U)) =
      cost T w m c f (smooth s (smooth r U)) :=
    Finset.expect_congr rfl fun g _ => congrArg (familySq T w) (read_comm T m c f r s U g)
  rw [eq]
  exact cost_smooth T m c hf w hw _ _

#print axioms variance
#print axioms dissipation
#print axioms smooth_comm_bound
end ConcreteF.TriEnergy.Residual
