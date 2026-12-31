import ConfineEnergyFan
import TwoCenterDefs

/-! # The confinement chart in an arbitrary finite frame -/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine

variable {k : Type*} [Field k] {x y z o l : RatFunc k} {w a b : k} {e d : ℕ}

def named (T : Table k) (w : k) (e : ℕ) (p : Paint)
    (x y z : RatFunc k) (i : T.Active) :=
  p.val (T.colors i x) = 1 ∧ p.val (T.colors i y) = 2 ∧ p.val (T.colors i z) = 3 ∧
  ∀ r : k, r ≠ 0 → RatFunc.C r ∈ opSet w (e+2) →
    p.val (T.colors i (y+RatFunc.C r*(x-y))) ≠ 2 ∧
    p.val (T.colors i (z+RatFunc.C r*(x-z))) ≠ 3

def base (y z : RatFunc k) (a : k) := y + RatFunc.C a * (z-y)
def tip (x y z : RatFunc k) (a b : k) := base y z a + RatFunc.C (b-a)*(x-y)

def chart (y z : RatFunc k) (a b : k) (h : a ≠ b) : Posn k :=
  motion 1 0 (Units.mk0 (RatFunc.C (b-a)) ((map_ne_zero _).mpr (sub_ne_zero.mpr h.symm)))
    (base y z a - RatFunc.C (b-a)*y)

theorem chart_apply (x y z : RatFunc k) (a b : k) (h : a ≠ b) :
    chart y z a b h x = tip x y z a b := by
  simp only [chart,motion_apply,sub_one_zero,Units.val_mk0,tip]
  ring

theorem tip_right (x y z : RatFunc k) (a b : k) :
    tip x y z a b = base y z b + RatFunc.C (b-a)*(x-z) := by
  simp only [tip,base,map_sub]; ring

theorem chart_y (y z : RatFunc k) (a b : k) (h : a ≠ b) :
    chart y z a b h y = base y z a := by rw [chart_apply,tip,sub_self,mul_zero,add_zero]

theorem chart_z (y z : RatFunc k) (a b : k) (h : a ≠ b) :
    chart y z a b h z = base y z b := by rw [chart_apply,tip_right,sub_self,mul_zero,add_zero]

theorem chart_left (y z : RatFunc k) (a b : k) (h : a ≠ b) :
    chart y z a b h = translation (base y z a-y) *
       dilation y (Units.mk0 (b-a) (sub_ne_zero.mpr h.symm)) := by
  ext1 r
  simp only [Equiv.Perm.mul_apply,translation_apply,dilation_apply,Units.val_mk0,chart_apply,tip]
  ring

theorem chart_right (y z : RatFunc k) (a b : k) (h : a ≠ b) :
    chart y z a b h = (translation (base y z b-z) * dilation z (-1)) *
       dilation z (Units.mk0 (a-b) (sub_ne_zero.mpr h)) := by
  ext1 r
  rw [chart_apply,tip_right]
  simp only [Equiv.Perm.mul_apply,translation_apply,dilation_apply,Units.val_mk0,Units.val_neg,
    Units.val_one,map_neg,map_one,map_sub]
  ring

theorem base_mem (hy : y ∈ opSet w e) (hz : z ∈ opSet w e) (ha : RatFunc.C a ∈ opSet w e) :
    base y z a ∈ opSet w (e+3) :=
  opSet_add (opSet_mono _ (by omega) hy) (opSet_mul (opSet_mono _ (by omega) ha) (opSet_sub hz hy))

theorem tip_mem (hx : x ∈ opSet w e) (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e) :
    tip x y z a b ∈ opSet w (e+4) := by
  unfold tip
  rw [map_sub]
  exact opSet_add (base_mem hy hz ha) (opSet_mono _ (by omega)
    (opSet_mul (opSet_sub hb ha) (opSet_sub hx hy)))

theorem chart_small (hy : y ∈ opSet w e) (hz : z ∈ opSet w e)
    (ha : RatFunc.C a ∈ opSet w e) (hb : RatFunc.C b ∈ opSet w e)
    (h : a ≠ b) : small w (e+4) (chart y z a b h) := by
  have p : RatFunc.C (b-a) ∈ opSet w (e+1) := by rw [map_sub]; exact opSet_sub hb ha
  apply small_motion
  · rw [Units.val_one,map_one]; exact opSet_one _ _
  · rw [map_zero]; exact opSet_zero _ _
  · exact opSet_mono _ (by omega) p
  exact opSet_sub (base_mem hy hz ha)
    (opSet_mono _ (by omega) (opSet_mul p (opSet_mono _ (by omega) hy)))

theorem base_plane (hy : y ∈ sectionPlane o l) (hz : z ∈ sectionPlane o l) (a : k) :
    base y z a ∈ sectionPlane o l := includes_run hy hz ⟨a,rfl⟩

theorem tip_plane (hx : x ∈ sectionPlane o l) (hy : y ∈ sectionPlane o l)
    (hz : z ∈ sectionPlane o l) (a b : k) : tip x y z a b ∈ sectionPlane o l := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨_,(hg.add ((hu.sub hg).scale a)).add ((hf.sub hg).scale (b-a)),by unfold tip base; ring⟩

theorem base_runs (y z : RatFunc k) (a b : k) : runs (base y z a) (z-y) (base y z b) :=
  ⟨b-a,by rw [map_sub]; unfold base; ring⟩

theorem ratio_mem {s : k} (ha : RatFunc.C a ∈ opSet w e)
    (hb : RatFunc.C b ∈ opSet w e) (hs : RatFunc.C s ∈ opSet w e) :
    RatFunc.C ((s-a)/(b-a)) ∈ opSet w (e+2) := by
  rw [map_div₀,map_sub,map_sub]
  exact opSet_div (opSet_sub hs ha) (opSet_sub hb ha)

theorem pre_left (x y z : RatFunc k) (a b s : k) (h : a ≠ b) :
    chart y z a b h (y+RatFunc.C ((s-a)/(b-a))*(x-y)) = tip x y z a s := by
  have nz : RatFunc.C (b-a) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr h.symm)
  rw [chart_apply,tip,tip,add_sub_cancel_left,map_div₀,← mul_assoc,mul_div_cancel₀ _ nz]

theorem pre_right (x y z : RatFunc k) (a b s : k) (h : a ≠ b) :
    chart y z a b h (z+RatFunc.C ((s-b)/(a-b))*(x-z)) = tip x y z s b := by
  have nz : RatFunc.C (a-b) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr h)
  rw [chart_apply,tip_right,tip_right,add_sub_cancel_left,map_div₀,← mul_assoc,
    show b-a = -(a-b) by ring,show b-s = -(s-b) by ring,map_neg,map_neg,
    neg_mul,mul_div_cancel₀ _ nz]

#print axioms chart_small
#print axioms pre_right
end ConcreteF.Confine
