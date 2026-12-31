import VecTreeRows

/-!
# Probability arrays for the arithmetic transfer in Note E

All distributions in this development are finite and exactly normalized.
The exponent box is viewed as a finite abelian group. Wrapping at its
ends only costs an error in the approximations by scalar arrays. An
average of translates on the cyclic group is an exact contraction.

The scalar comparisons are dual bounds against functions with absolute
value at most one. We do not assume comparisons for vector-valued
tests or for any representation.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Residual

/-- A probability law with a specified (possibly repeated) finite list of atoms. -/
structure Law (X : Type) where
  idx : Type
  fin : Fintype idx
  p : idx → ℝ
  point : idx → X
  valid : IsLaw p

attribute [instance] Law.fin

variable {X Y Z G : Type} {I : Type} [Fintype I]

namespace Law

def eval (p : Law X) (f : X → ℝ) := wgt p.p (f ∘ p.point)

def pack (w : I → ℝ) (hw : IsLaw w) (f : I → X) : Law X :=
  ⟨I,inferInstance,w,f,hw⟩

def dirac (x : X) : Law X :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => x, ⟨fun _ => by norm_num, by simp⟩⟩

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X :=
  ⟨X, inferInstance,fun _ => (Fintype.card X : ℝ)⁻¹, id,
    ⟨fun _ => by positivity, by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')⟩⟩

theorem uniform_eval [Fintype X] [Nonempty X] (f : X → ℝ) :
    (uniform X).eval f = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  rfl

def map (p : Law X) (f : X → Y) : Law Y :=
  ⟨p.idx, inferInstance,p.p,f ∘ p.point,p.valid⟩

theorem map_eval (p : Law X) (f : X → Y) (g : Y → ℝ) :
    (p.map f).eval g = p.eval (fun x => g (f x)) := rfl

def bind (p : Law X) (z : X → Law Y) : Law Y where
  idx := Σ i : p.idx, (z (p.point i)).idx
  fin := inferInstance
  p i := p.p i.1 * (z (p.point i.1)).p i.2
  point i := (z (p.point i.1)).point i.2
  valid := by
    constructor
    · exact fun i => mul_nonneg (p.valid.nn _) ((z _).valid.nn _)
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, (z _).valid.total, mul_one, p.valid.total]

theorem bind_eval (p : Law X) (z : X → Law Y) (f : Y → ℝ) :
    (p.bind z).eval f = p.eval (fun x => (z x).eval f) := by
  change (∑ i : Σ i : p.idx, (z (p.point i)).idx,
    (p.p i.1 * (z (p.point i.1)).p i.2) * f ((z (p.point i.1)).point i.2)) = _
  rw [Fintype.sum_sigma]
  simp only [eval,wgt,Function.comp_apply,Finset.mul_sum,mul_assoc]

theorem change (p : Law X) {f g : X → ℝ} (h : ∀ x, f x = g x) :
    p.eval f = p.eval g := congrArg _ (funext h)

theorem mono (p : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.eval f ≤ p.eval g := wgt_mono p.valid.nn (fun _ => h _)

theorem const (p : Law X) (r : ℝ) : p.eval (fun _ => r) = r := p.valid.const r

theorem le (p : Law X) {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    p.eval f ≤ c := p.valid.le (fun _ => h _)

theorem nonneg (p : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ p.eval f := wgt_nn p.valid.nn (fun _ => h _)

theorem swap (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    p.eval (fun x => q.eval (f x)) = q.eval (fun y => p.eval (fun x => f x y)) :=
  TriEnergy.swap p.p q.p (fun i j => f (p.point i) (q.point j))

theorem add (p : Law X) (f g : X → ℝ) :
    p.eval (fun x => f x + g x) = p.eval f + p.eval g := wgt_add _ _ _

theorem sub (p : Law X) (f g : X → ℝ) :
    p.eval (fun x => f x - g x) = p.eval f - p.eval g := by
  simp only [eval,wgt,Function.comp_apply,mul_sub,Finset.sum_sub_distrib]

theorem smul (p : Law X) (a : ℝ) (f : X → ℝ) :
    p.eval (fun x => a * f x) = a * p.eval f := mul_wgt p.p _ a

theorem abs_le (p : Law X) (f : X → ℝ) :
    |p.eval f| ≤ p.eval (fun x => |f x|) := by
  unfold eval wgt
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg (p.valid.nn _)]

theorem abs_le_of (p : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, |f x| ≤ a) :
    |p.eval f| ≤ a := (p.abs_le _).trans (p.le h)

theorem swap_mean [Fintype G] [Nonempty G] (p : Law X) (f : G → X → ℝ) :
    (𝔼 g, p.eval (f g)) = p.eval (fun x => 𝔼 g, f g x) := by
  simp_rw [← Law.uniform_eval]
  exact Law.swap _ _ _

theorem exists_le (p : Law X) (f : X → ℝ) : ∃ x, f x ≤ p.eval f := by
  have hp : ∃ i, 0 < p.p i := by
    by_contra! h
    have H := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [p.valid.total] at H
    linarith
  obtain ⟨i,hi⟩ := hp
  by_contra! h
  have err : 0 < p.eval (fun x => f x - p.eval f) := by
    refine Finset.sum_pos' ?_ ⟨i,Finset.mem_univ _,?_⟩
    · exact fun j _ => mul_nonneg (p.valid.nn j) (sub_nonneg.mpr (h _).le)
    exact mul_pos hi (sub_pos.mpr (h _))
  rw [p.sub f (fun _ => p.eval f),p.const,sub_self] at err
  exact (lt_irrefl _ err)

end Law

variable [Fintype G]
abbrev Profile (G X : Type) := G → Law X

/-- Mean dual testing error. The bounded test may vary by exponent. -/
def Near (t : ℝ) (p q : Profile G X) : Prop :=
  ∀ F : G → X → ℝ, (∀ g x, |F g x| ≤ 1) →
     |(𝔼 g, (p g).eval (F g)) - (𝔼 g, (q g).eval (F g))| ≤ t

def blendLaw (r : Law Y) (p : Y → Profile G X) : Profile G X :=
  fun g => r.bind (fun i => p i g)

omit [Fintype G] in
theorem blendLaw_eval (r : Law Y) (p : Y → Profile G X) (g : G) (f : X → ℝ) :
    (blendLaw r p g).eval f = r.eval (fun i => (p i g).eval f) :=
  r.bind_eval _ f

variable [CommGroup G]

def rotate (a : G) (p : Profile G X) : Profile G X := fun g => p (a*g)

def smooth (r : Law G) (p : Profile G X) : Profile G X :=
  blendLaw r (fun a => rotate a p)

omit [Fintype G] in
theorem smooth_eval (r : Law G) (p : Profile G X) (g : G) (f : X → ℝ) :
    (smooth r p g).eval f = r.eval (fun a => (p (a*g)).eval f) :=
  blendLaw_eval _ _ _ _

theorem Near.rotate_right {p q : Profile G X} {t : ℝ} (h : Near t p q) (a : G) :
    Near t (rotate a p) (rotate a q) := by
  intro F hf
  let test := fun g => F (a⁻¹*g)
  have eq (z : Profile G X) : (𝔼 g, (rotate a z g).eval (F g)) = 𝔼 g, (z g).eval (test g) :=
    Fintype.expect_equiv (Equiv.mulLeft a) _ _ (fun g => by simp only [rotate, test,
      Equiv.coe_mulLeft,inv_mul_cancel_left])
  rw [eq,eq]
  exact h test (fun g x => hf _ x)

theorem Near.blend_right {t : ℝ} {p q : Y → Profile G X} (h : ∀ i, Near t (p i) (q i))
    (r : Law Y) : Near t (blendLaw r p) (blendLaw r q) := by
  intro F hf
  simp only [blendLaw_eval]
  rw [Law.swap_mean r (fun g i => (p i g).eval (F g)),
    Law.swap_mean r (fun g i => (q i g).eval (F g)), ← r.sub]
  exact r.abs_le_of (fun i => h i F hf)

theorem Near.smooth_right {p q : Profile G X} {t : ℝ} (h : Near t p q) (r : Law G) :
    Near t (smooth r p) (smooth r q) :=
  Near.blend_right (fun i => h.rotate_right i) r

#print axioms Law.bind_eval
#print axioms Near.smooth_right
end ConcreteF.TriEnergy.Residual
