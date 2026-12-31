import ChildMotion
import Plateau
import RayLawScalar
import LoneDilateWindow
import TwoCenterCost

/-! # The bounded negative list in the normalized child plane -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.SecondChart
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Child.Witness

def event (T : Table Ground) (m : Posn Ground) (D : ℕ) (p : Paint) (i : T.Active) :=
  p.val (T.colors i (m RatFunc.X)) = 1 ∧
  p.val (T.colors i (m 0)) = 2 ∧ p.val (T.colors i (m 1)) = 3 ∧
  ∀ R ∈ Windows.plane D, (¬∃ a : Ground, R = RatFunc.C a) →
    p.val (T.colors i (m R)) ≠ 2 ∧ p.val (T.colors i (m R)) ≠ 3

variable {k : Type*} [Field k] {w c a : k} {u d : ℕ}

theorem inj (c : k) : Function.Injective (base c) := by
  intro r s e
  have eq := congrArg (fun p : Posn k => p RatFunc.X) e
  simp only [base_X] at eq
  have nz : RatFunc.X - RatFunc.C c ≠ 0 :=
    sub_ne_zero.mpr (fun h => variable_varies ⟨c,h⟩)
  exact Units.ext (inv_injective (RatFunc.C_injective
    (mul_right_cancel₀ nz (add_left_cancel eq))))

local instance (priority := 2500) unitDec : DecidableEq kˣ := fun a b => Classical.propDecidable (a = b)

theorem boundary (c : k) (F : Finset kˣ) (r : kˣ) :
    excess (F.image (base c)) (base c r) ≤ excess F r := by
  unfold excess
  apply le_trans _ (Finset.card_image_le (f := base c))
  apply Finset.card_le_card
  intro g hg
  obtain ⟨m,ne⟩ := Finset.mem_filter.mp hg
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp m
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hs,fun t =>
    ne (by rw [← base_mul]; exact Finset.mem_image_of_mem _ t)⟩)

theorem room (hu : 100 ≤ u) : 5*RayLaw.height u + 40 ≤ E u := by
  have le : 100 ≤ RayLaw.height u := hu.trans (RayLaw.le_height _)
  have t := Nat.mul_le_mul_right (RayLaw.height u) le
  rw [← sq] at t
  have p := Row.Sc.pow_le_P le (by decide : 2 ≤ 125)
  have q := RayLaw.room hu
  omega

theorem nonconst (c : k) (r : kˣ) : ¬ ∃ a : k, base c r RatFunc.X = RatFunc.C a := by
  rintro ⟨b,eq⟩
  exact variable_varies ⟨b,(base c r).injective (eq.trans (base_C c r b).symm)⟩

theorem label (c : k) (r : kˣ) :
    base c r RatFunc.X = sec (((r:k)⁻¹),c-((r:k)⁻¹)*c) := by
  simp only [base_X,sec,lin,map_sub,map_mul]
  ring

theorem negative {c : Ground} {r s : Groundˣ} (hu : 100 ≤ u)
    (hc : RatFunc.C c ∈ opSet omegaK u) (hr : RatFunc.C (r:Ground) ∈ opSet omegaK (RayLaw.height u))
    (hs : RatFunc.C (s:Ground) ∈ opSet omegaK (RayLaw.height u)) :
    base c (s*r⁻¹) RatFunc.X ∈ Windows.plane (E u) := by
  have n := room hu
  have l := RayLaw.le_height u
  rw [label]
  apply Finset.mem_image_of_mem
  apply (Windows.mem_points _).mpr
  have v : RatFunc.C (((s*r⁻¹ : Groundˣ):Ground)⁻¹) ∈ opSet omegaK (RayLaw.height u+3) := by
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_inv₀,map_mul,map_inv₀]
    exact opSet_inv (opSet_mul (opSet_mono _ (Nat.le_succ _) hs) (opSet_inv hr))
  refine ⟨opSet_mono _ (by omega) v,?_⟩
  dsimp only
  rw [map_sub,map_mul]
  exact opSet_mono _ (by omega : RayLaw.height u+5 ≤ E u) (opSet_sub
    (opSet_mono _ (by omega) hc) (opSet_mul v (opSet_mono _ (by omega) hc)))

def rayMarks (c a : k) (F : Finset kˣ) :=
  insert (RatFunc.C a) (F.image (fun r => base c r⁻¹ RatFunc.X))

theorem ray_mass (T : Table k) (hu : 100 ≤ u) (hd : E u ≤ d)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (p : Paint) (hc : RatFunc.C c ∈ opSet w u) (ha : RatFunc.C a ∈ opSet w u)
    {F : Finset kˣ} (hf : ∀ r ∈ F, RatFunc.C r.val ∈ opSet w (RayLaw.height u)) :
    sqNorm T (TwoCenter.Star.window T (T.expand w d) (RatFunc.C c) (rayMarks c a F) p) ≤ 2 := by
  have r := room hu
  have l := RayLaw.le_height u
  rw [TwoCenter.Star.window_mass,← mul_one (2:ℝ)]
  apply T.expanded_le _ (fun χ => Stars.lone (RatFunc.C c) (rayMarks c a F) (p.val ∘ χ))
    zero_le_one size
  intro g hg
  apply Stars.lone_bound (y := RatFunc.C a) (z := RatFunc.X) (test g hg) T.nn p
  · refine Finset.insert_subset (opSet_mono _ (by omega) hc)
      (Finset.insert_subset (opSet_mono _ (by omega) ha) ?_)
    intro z hz
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    rw [base_X, Units.val_inv_eq_inv_val,inv_inv]
    exact opSet_mono _ (by omega : RayLaw.height u+3 ≤ d)
      (opSet_add (opSet_mono _ (by omega) hc) (opSet_mul (opSet_mono _ (Nat.le_succ _) (hf s hs))
        (opSet_sub (opSet_X _ _) (opSet_mono _ (by omega) hc))))
  · refine ⟨0,1,one_ne_zero,?_⟩
    rintro ⟨z,hz⟩
    have sec' (z : k × k) : sec z ∈ sectionPlane (0:RatFunc k) 1 :=
      ⟨_,⟨z.1,z.2,rfl⟩,by simp [sec]⟩
    have const (s : k) : RatFunc.C s ∈ sectionPlane (0:RatFunc k) 1 := by
      simpa [sec,lin] using sec' (0,s)
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact const _
    rcases Finset.mem_insert.mp h with rfl|h
    · exact const _
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    change base c s⁻¹ RatFunc.X ∈ sectionPlane (0:RatFunc k) 1
    rw [label]
    exact sec' _
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|h
  · exact ⟨_,Finset.mem_insert_self ..,1,by simp⟩
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),_,base_X _ _⟩

#print axioms ray_mass
end ConcreteF.Child.Witness
