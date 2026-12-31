import ResidualLaw

/-!
# The quadratic form for arrays of sampled scalars

The proofs allow an arbitrary finite number of components and arbitrary
nonnegative, possibly vanishing, component weights.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {k I G A : Type} [Field k]
variable (T : Table k) (m c : I → k)

def single (f : Vectors T I) (x : k) : Vectors T I :=
  fun i => dilate T (m i) (c i) x (f i)

def readLaw (p : Law k) (f : Vectors T I) : Vectors T I :=
  blend T m c p.p (fun j _ => p.point j) f

theorem read_as_mix (p : Law k) (f : Vectors T I) :
    readLaw T m c p f = familyMix T p.p (fun i => single T m c f (p.point i)) := rfl

theorem read_bind (r : Law A) (p : A → Law k) (f : Vectors T I) :
    readLaw T m c (r.bind p) f =
      familyMix T r.p (fun a => readLaw T m c (p (r.point a)) f) := by
  funext i j
  exact r.bind_eval p (fun x => dilate T (m i) (c i) x (f i) j)

def principal (r : Law kˣ) (U : Profile G k) : Profile G k :=
  fun g => r.bind (fun a => (U g).map (fun x => ↑a*x))

theorem read_principal (r : Law kˣ) (U : Profile G k) (g : G) (f : Vectors T I) :
    readLaw T m c (principal r U g) f =
      readLaw T m c (U g) (average T (action m c) r.p r.point f) := by
  simp only [principal,read_bind]
  conv_rhs => rw [readLaw,blend_average]
  unfold average
  apply congrArg (familyMix T r.p)
  funext a i y
  change (U g).eval (fun x => dilate T (m i) (c i) (↑(r.point a)*x) (f i) y) =
    (U g).eval (fun x => shift T (rowOp (m i) (c i) (r.point a))
      (dilate T (m i) (c i) x (f i)) y)
  apply Law.change
  intro x
  rw [dilate_mul,dilate_unit]

variable {f : Vectors T I} (hf : ∀ i, FiniteVec T (f i))
include hf

theorem single_finite (x : k) (i : I) : FiniteVec T (single T m c f x i) :=
  dilate_finite T (hf i) _ _ _

theorem read_finite (p : Law k) (i : I) : FiniteVec T (readLaw T m c p f i) :=
  finiteVec_familyMix T p.p (V := fun a => single T m c f (p.point a))
    (fun _ => single_finite _ _ _ hf _) i

variable [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
include hw

theorem read_sq (p : Law k) :
    familySq T w (readLaw T m c p f) ≤ familySq T w f :=
  (rowKernel T m c w hw p.valid (fun a _ => p.point a)).bound f hf

omit hw in
theorem read_pair (p : Law k) (v : Vectors T I) :
    familyPair T w (readLaw T m c p f) v =
      p.eval (fun x => familyPair T w (single T m c f x) v) :=
  familyPair_mix_left T w p.p (fun _ => single_finite _ _ _ hf _) v

omit hf in
theorem single_le (x : k) :
    familySq T w (single T m c f x) ≤ familySq T w f :=
  wgt_mono hw (fun _ => dilate_sq _ _ _ _ _)

theorem read_kernel_bound (size : familySq T w f ≤ 1) (x : k) (p : Law k) :
    |familyPair T w (single T m c f x) (readLaw T m c p f)| ≤ 1 := by
  refine (familyPair_le T w hw (single_finite T m c hf x) (read_finite T m c hf p)).trans ?_
  have b : familyNorm T w (single T m c f x) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [one_pow] using (single_le T m c w hw x).trans size⟩
  have d : familyNorm T w (readLaw T m c p f) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa only [one_pow] using (read_sq T m c hf w hw p).trans size⟩
  exact (mul_le_mul_of_nonneg_right b (familyNorm_nn T w _)).trans ((one_mul _).trans_le d)

variable [Fintype G]
def cost (T : Table k) (w : I → ℝ) (m c : I → k) (f : Vectors T I) (U : Profile G k) :=
  𝔼 g, familySq T w (readLaw T m c (U g) f)

omit hf in
theorem cost_nn (U : Profile G k) : 0 ≤ cost T w m c f U :=
  Finset.expect_nonneg (fun _ _ => familySq_nonneg T w hw _)

theorem cost_le [Nonempty G] (U : Profile G k) :
    cost T w m c f U ≤ familySq T w f :=
  Finset.expect_le Finset.univ_nonempty (fun _ _ => read_sq T m c hf w hw _)

theorem cost_principal [Nonempty G] (r : Law kˣ) (U : Profile G k) :
    cost T w m c f (principal r U) ≤ familySq T w (average T (action m c) r.p r.point f) := by
  simp only [cost,read_principal]
  exact cost_le T m c (average_finite T _ hf r.p r.point) w hw _

theorem cost_near (size : familySq T w f ≤ 1)
    {t : ℝ} {U V : Profile G k} (h : Near t U V) :
    |cost T w m c f U - cost T w m c f V| ≤ 2*t := by
  let B := fun (U V : Profile G k) =>
    𝔼 g, familyPair T w (readLaw T m c (U g) f) (readLaw T m c (V g) f)
  have upper (Z : Profile G k) : |B U Z - B V Z| ≤ t := by
    have a := h (fun g x => familyPair T w (single T m c f x) (readLaw T m c (Z g) f))
      (fun _ _ => read_kernel_bound T m c hf w hw size _ _)
    simpa only [B,read_pair T m c hf w] using a
  have self (Z : Profile G k) : B Z Z = cost T w m c f Z := by
    simp only [B,cost,familyPair_self]
  have symm : B V U = B U V := Finset.expect_congr rfl fun _ _ => familyPair_comm _ _ _ _
  rw [← self,← self]
  have b := upper U
  rw [symm] at b
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp (upper V)).1,
    (abs_le.mp (upper V)).2]

theorem cost_blend (r : Law A) (p : A → Profile G k) [Nonempty G] :
    cost T w m c f (blendLaw r p) ≤ r.eval (fun a => cost T w m c f (p a)) := by
  unfold cost
  rw [← Law.swap_mean r (fun g a => familySq T w (readLaw T m c (p a g) f))]
  apply expect_mono
  intro g
  rw [blendLaw,read_bind]
  exact familySq_mix_le T w hw r.valid (fun _ => read_finite T m c hf _)

variable [CommGroup G]

omit hf hw in
theorem cost_rotate (a : G) (U : Profile G k) :
    cost T w m c f (rotate a U) = cost T w m c f U :=
  Fintype.expect_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)

theorem cost_smooth (r : Law G) (U : Profile G k) :
    cost T w m c f (smooth r U) ≤ cost T w m c f U :=
  (cost_blend T m c hf w hw r _).trans (r.le fun a => (cost_rotate T m c w a U).le)

#print axioms read_principal
#print axioms cost_near
#print axioms cost_smooth
end ConcreteF.TriEnergy.Residual
