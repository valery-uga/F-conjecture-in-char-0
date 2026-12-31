import ObliqueTest

/-!
# The unrestricted dilation at the original pole

In the chart with supporting line k X and third point 1, the row
action fixing k X takes each constant to its scalar multiple. The
lone-point test then supplies a unit vector with no coverage loss.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Signed (atCore multipliers)
open ConcreteF.JointWindow (UnitVector)
open ConcreteF.Child.Witness (rename swap10)
open ConcreteF.TwoCenter
open ConcreteF.SecondChart (timesX)
open ExplicitCurve (E)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def axis := rowOp (0:Ground) 0

theorem axis_conj (r : Groundˣ) : axis r = timesX * Child.base 0 r * timesX⁻¹ := by
  have e : ObliqueQuartet.n (0:Ground) = 1 := by
    ext1 R
    rw [ObliqueQuartet.n_apply,map_zero,sub_zero,div_self RatFunc.X_ne_zero,one_mul]
    rfl
  simpa only [e,neg_zero,one_mul,inv_one,mul_one,axis] using ObliqueQuartet.n_conj 0 r

theorem axis_C (r : Groundˣ) (a : Ground) : axis r (C a) = C (r.val*a) := by
  simp [axis,Child.row_apply,Child.base_C]

theorem axis_X (r : Groundˣ) : axis r X = X := by
  have e : X = lin (1:Ground) 0 := by simp [lin]
  rw [axis,e,rowOp_lin]
  simp

theorem axis_inj : Function.Injective axis := by
  intro r s eq
  have e := congrArg (fun p : Posn Ground => p (C 1)) eq
  simp only [axis_C,mul_one] at e
  exact Units.ext (RatFunc.C_injective e)

local instance (priority := 2500) unitDec : DecidableEq Groundˣ :=
  fun a b => Classical.propDecidable (a = b)

theorem boundary (F : Finset Groundˣ) (r : Groundˣ) :
    excess (F.image axis) (axis r) ≤ excess F r := by
  unfold excess
  apply le_trans _ (Finset.card_image_le (f := axis))
  apply Finset.card_le_card
  intro g hg
  obtain ⟨m,ne⟩ := Finset.mem_filter.mp hg
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp m
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs,fun t =>
    ne (by unfold axis; rw [← rowOp_mul]; exact Finset.mem_image_of_mem _ t)⟩)

theorem axis_one (s r : Groundˣ) :
    axis s (dilation (C 0*X) r⁻¹ 1) = dilation (C 0*X) (s*r⁻¹) 1 := by
  simp only [dilation_apply,map_zero,zero_mul,sub_zero,mul_one,zero_add,Units.val_mul]
  exact axis_C s _

variable {T : Table Ground} {m : Posn Ground} {N L d : ℕ} {p : Paint}
    {s : Groundˣ} {i : T.Active}

theorem covers (h : ObliqueFreq.named T m N p i) (sn : C s.val ∈ opSet omegaK L)
    (neg : L+4 ≤ N) (room : (T.act (axis s)⁻¹ (T.act m⁻¹ (row T T.core i))).1 ∈ T.expand omegaK d) :
    shift T (axis s) (ObliqueFreq.half T d L 0 (rename p swap10))
      (T.act m⁻¹ (row T T.core i)) = 1/2 := by
  let t := T.act (axis s)⁻¹ (T.act m⁻¹ (row T T.core i))
  let q := rename p swap10
  let W := Star.window T (T.expand omegaK d) (C (0:Ground)*X) (ObliqueFreq.marks 0 L) q
  have read (R) : (q.val ∘ T.read t) R = q.val (T.colors i (m (axis s R))) := by
    unfold t
    rw [Function.comp_apply,T.read_pull,T.read_pull]
    rfl
  change 1/2 * W t = 1/2
  suffices h : W t = 1 by rw [h,mul_one]
  have nam := h.left
  have zx : q.val (T.colors i (m X)) = 2 := (congrArg swap10.val h.2.1).trans (by decide)
  have b : axis s 0 = 0 := by simpa using axis_C s 0
  have a : C (1-(0:Ground))*X = X := by simp
  apply flag_true
  refine ⟨room,?_,⟨_,Finset.mem_insert_self ..,?_⟩,
    ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ObliqueFreq.mult_at.mpr sn)),?_⟩,?_⟩
  · rw [read,map_zero,zero_mul,b]
    simpa only [map_zero,zero_mul] using nam.1
  · rw [read,a,axis_X,zx]
  · rw [read,axis_one,mul_inv_cancel]
    simpa only [dilation_apply,Units.val_one,map_one,one_mul,add_sub_cancel] using nam.2.1
  rintro R hR eq
  rw [read] at eq
  rcases Finset.mem_insert.mp hR with rfl|hR
  · rw [a,axis_X,zx] at eq
    exact (by decide : (2:Fin 4) ≠ 1) eq |>.elim
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hR
  rw [axis_one] at eq
  obtain ⟨mem,no⟩ := ObliqueFreq.negative (h:=0) (.inl rfl) sn (ObliqueFreq.mult_at.mp hr) neg
  exact (nam.2.2 _ mem no eq).elim

#print axioms axis_conj
#print axioms covers
end ConcreteF.Oblique
