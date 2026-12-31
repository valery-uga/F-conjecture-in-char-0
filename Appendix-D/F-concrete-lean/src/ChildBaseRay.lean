import ChildBaseDefs

/-! # A full multiplier witness on a single ray -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.TwoCenter
open ExplicitCurve (E)
noncomputable section
namespace ConcreteF.Child.Witness

variable {a c : Ground} {u d : ℕ} {m : Posn Ground} {T : Table Ground}

def names (T : Table Ground) (m : Posn Ground) (D : ℕ) (c a : Ground) (p : Paint)
    (i : T.Active) :=
  p.val (T.colors i (m (RatFunc.C c))) = 1 ∧ p.val (T.colors i (m (RatFunc.C a))) = 2 ∧
  p.val (T.colors i (m RatFunc.X)) = 3 ∧
  ∀ R ∈ Windows.plane D, (¬∃ a : Ground, R = RatFunc.C a) →
    p.val (T.colors i (m R)) ≠ 1

theorem single (hu : 100 ≤ u) (hd : E u ≤ d) (hm : small omegaK u m)
    (test : T.tests omegaK d) (size : (T.expand omegaK d).card ≤ 2*T.core.card)
    (p : Paint) (hc : RatFunc.C c ∈ opSet omegaK u) (ha : RatFunc.C a ∈ opSet omegaK u) :
    ∃ f : T.Point → ℝ, FiniteVec T f ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧ rootNorm T f ≤ 1 ∧
      (∀ r : Groundˣ, RatFunc.C (r:Ground) ∈ opSet omegaK u →
        rootNorm T (shift T (base c r) f - f) ≤ (u:ℝ)⁻¹) ∧
      ∀ i : T.Active, names T m (E u) c a p i →
        1/8 ≤ shift T m f (row T T.core i) := by
  obtain ⟨F,live,hF,err⟩ := RayLaw.scales omegaK hu
  let V := F.image (base c)
  have ne : V.Nonempty := live.image _
  let W := Star.window T (T.expand omegaK d) (RatFunc.C c) (rayMarks c a F) p
  let v := (1/2:ℝ) • W
  have finite : FiniteVec T v := (Star.window_finite T _ _ _ _).smul _
  have mass : sqNorm T W ≤ 2 := ray_mass T hu hd test size p hc ha hF
  have norm : rootNorm T v ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨zero_le_one,?_⟩
    change sqNorm T ((1/2:ℝ) • W) ≤ _
    rw [sqNorm_smul]
    linarith only [mass]
  have range (i : T.Point) : 0 ≤ v i ∧ v i ≤ 1 := by
    have q : 0 ≤ W i := flag_nn _
    have t : W i ≤ 1 := flag_le _
    change 0 ≤ 1/2 * W i ∧ 1/2 * W i ≤ 1
    constructor <;> linarith only [q,t]
  refine ⟨Star.average T V v,Star.average_finite T V finite,Star.average_range T ne range,
    Star.average_norm T ne finite norm,?_,?_⟩
  · intro r hr
    apply Star.average_drift T ne finite norm (by omega)
    unfold V
    rw [Finset.card_image_of_injective _ (inj c)]
    exact (Nat.mul_le_mul (by omega) (boundary c F r)).trans (err r hr)
  intro i acts
  obtain ⟨cx,cy,cz,alone⟩ := acts
  apply le_trans (by norm_num : (1:ℝ)/8 ≤ 1/2)
  apply le_of_eq
  symm
  apply Star.average_value T ne
  intro g hg
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hg
  let j := row T T.core i
  let t := T.act (base c s)⁻¹ (T.act m⁻¹ j)
  change 1/2 * W t = 1/2
  suffices h : W t = 1 by rw [h,mul_one]
  have read (R) :
      (p.val ∘ T.read t) R = p.val (T.colors i (m (base c s R))) := by
    unfold t
    rw [Function.comp_apply,T.read_pull,T.read_pull]
    rfl
  have l := RayLaw.le_height u
  have budget := room hu
  have sm := (base_small (opSet_mono _ l hc) (hF s hs)).inv.mul hm.inv
  have ok : t.1 ∈ T.expand omegaK d := by
    refine Finset.mem_image₂.mpr ⟨_,mem_pool.mpr (sm.mono (by omega)),_,i.1.property,?_⟩
    exact mul_assoc _ _ _
  apply flag_true
  refine ⟨ok,?_,⟨RatFunc.C a,Finset.mem_insert_self ..,?_⟩,
    ⟨base c s⁻¹ RatFunc.X,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs),?_⟩,?_⟩
  · rw [read,base_C,cx]
  · rw [read,base_C,cy]
  · rw [read,base_inv,show base c s ((base c s)⁻¹ RatFunc.X) = RatFunc.X from (base c s).apply_symm_apply _,cz]
  intro R hR eq
  rw [read] at eq
  rcases Finset.mem_insert.mp hR with rfl|h
  · rw [base_C,cy] at eq
    exact (by decide : (2:Fin 4) ≠ 1) eq |>.elim
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
  change p.val (T.colors i (m (base c s (base c r⁻¹ RatFunc.X)))) = 1 at eq
  rw [← Equiv.Perm.mul_apply (base c s) (base c r⁻¹),← base_mul] at eq
  exact (alone _ (negative hu hc (hF r hr) (hF s hs)) (nonconst c _) eq).elim

#print axioms single
end ConcreteF.Child.Witness
