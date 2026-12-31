import Folner
import FRMomEnergyLaw

/-!
# Scalar finite sets with small outgoing boundaries

The generators are all the elements of a commutative group whose
injective codes have the required arithmetic depth. The same argument
works for the additive and multiplicative scalar groups.
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.RayLaw

variable {k G : Type*} [Field k] {u : ℕ}

def height (u : ℕ) := (P u)^6

theorem le_height (u : ℕ) : u ≤ height u :=
  (P.grows u).trans (Nat.le_self_pow (by decide) _)

theorem room (hu : 100 ≤ u) : P (height u) + 3 ≤ E u := by
  have start : height u ≤ P (P u) := by
    have h : 100*height u ≤ P (P u) := Split.step_power hu
    omega
  have hi := P.mono start
  have bound := Split.step_power (hu.trans ((P.grows _).trans (P.grows _)))
  have q : P (P (P u)) ≤ (P (P (P u)))^6 := Nat.le_self_pow (by decide) _
  have r := (hu.trans (le_height u)).trans (P.grows _)
  have hi' : P (height u) + 3 ≤ P (P (P (P u))) := by
    unfold Split.stepBound at bound
    omega
  exact hi'.trans (ExplicitCurve.repeat_size P P (ExplicitCurve.srefl _)
    ((show 4 ≤ u by omega).trans (Nat.le_self_pow (show u ≠ 0 by omega) _)) (le_refl u))

theorem op_count (w : k) (hu : 100 ≤ u) : (opSet w u).card ≤ P u := by
  have h := Nat.mul_le_mul_right u hu
  rw [← sq] at h
  have a := (show 2+2*u ≤ u^2 by omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 20))
  exact (opSet_card w u).trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (a.trans Nat.lt_two_pow_self.le)))

theorem count {w : k} {F : Finset G} {φ : G → RatFunc k}
    (hu : 100 ≤ u) (inj : Function.Injective φ) (dep : ∀ g ∈ F, φ g ∈ opSet w u) :
    F.card ≤ P u := by
  have sub : F.image φ ⊆ opSet w u := by
    intro y hy
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hy
    exact dep g hg
  rw [← Finset.card_image_of_injective F inj]
  exact (Finset.card_le_card sub).trans (op_count w hu)

theorem choose [CommGroup G] (w : k) (hu : 100 ≤ u) (φ : G → RatFunc k)
    (inj : Function.Injective φ) (zero : φ 1 ∈ opSet w 0)
    (step : ∀ {m g h}, φ g ∈ opSet w m → φ h ∈ opSet w m → φ (g*h) ∈ opSet w (m+1)) :
    ∃ F : Finset G, F.Nonempty ∧ (∀ g ∈ F, φ g ∈ opSet w (height u)) ∧
      ∀ g, φ g ∈ opSet w u → 4*u*excess F g ≤ F.card := by
  let S := (opSet w u).preimage φ inj.injOn
  have member (g) : g ∈ S ↔ φ g ∈ opSet w u := Finset.mem_preimage
  let D := 4*u*P u
  have hp := P.grows u
  have pos : 0 < D := Nat.mul_pos (by omega) (by omega)
  have cnt := count (F := S) hu inj (fun g hg => (member g).mp hg)
  have bound : D ≤ (P u)^3 := by
    refine (Nat.mul_le_mul_right (P u) (Nat.mul_le_mul
      (show 4 ≤ P u by omega) hp)).trans_eq ?_
    ring
  have high : u+4 ≤ (P u)^2 := by
    have h : 2*P u ≤ P u*P u := Nat.mul_le_mul_right _ (by omega)
    rw [sq]
    omega
  have cost : S.card * D * (u+4) ≤ height u := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul cnt bound) high).trans_eq ?_
    unfold height
    ring
  have mult {m : ℕ} {g h : G} (hg : φ g ∈ opSet w m) (hh : φ h ∈ opSet w u) :
      φ (g*h) ∈ opSet w (m+(u+4)) :=
    opSet_mono _ (show m+u+1 ≤ m+(u+4) by omega)
      (step (opSet_mono _ (by omega) hg) (opSet_mono _ (by omega) hh))
  obtain ⟨A,q,near⟩ := Law.abelian (G := G) (U := fun _ => True)
    (W := fun m g => φ g ∈ opSet w m) (d := u) pos trivial
    (fun _ _ => trivial) (fun _ _ => mul_comm _ _) zero
    (fun h hg => opSet_mono _ h hg) mult S (fun _ _ => trivial)
    (fun g hg => (member g).mp hg)
  have budget : 4*u*S.card*1 ≤ D := by rw [mul_one]; exact Nat.mul_le_mul_left _ cnt
  obtain ⟨F,hF,sub,err⟩ := Law.choose_level S near budget pos
  refine ⟨F,hF,?_,?_⟩
  · intro g hg
    obtain ⟨i,rfl⟩ := sub g hg
    exact opSet_mono w cost (q i).2
  intro g hg
  exact (Nat.mul_le_mul_left _ (Finset.single_le_sum (f := excess F)
    (fun _ _ => Nat.zero_le _) ((member g).mpr hg))).trans err

private theorem sum_abs {X : Type*} (F : Finset X) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |∑ x ∈ F, f x| ≤ F.card :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => hf _).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,mul_one]))

theorem move [Group G] {F : Finset G} (hF : F.Nonempty) (hu : 0 < u) (g : G)
    (edge : 4*u*excess F g ≤ F.card) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(𝔼 x ∈ F, f (g*x)) - (𝔼 x ∈ F, f x)| ≤ (2*(u:ℝ))⁻¹ := by
  let V := F.image (fun h => g*h)
  have count : V.card = F.card := Finset.card_image_of_injective _ (Equiv.mulLeft g).injective
  have exits : (V \ F).card = excess F g := by
    symm
    apply Finset.card_bij (fun x _ => g*x)
    · intro x h
      obtain ⟨hx,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx,hn⟩
    · exact fun _ _ _ _ h => mul_left_cancel h
    intro x hx
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,hn⟩,rfl⟩
  have eq : (∑ x ∈ F, f (g*x)) = ∑ y ∈ V, f y := by
    unfold V
    rw [Finset.sum_image]
    exact (Equiv.mulLeft g).injective.injOn
  have cancel : (∑ h ∈ V, f h) - (∑ h ∈ F, f h) =
      (∑ h ∈ V \ F, f h) - (∑ h ∈ F \ V, f h) := by
    rw [← Finset.sum_inter_add_sum_sdiff V F f,← Finset.sum_inter_add_sum_sdiff F V f,
      Finset.inter_comm V F, add_sub_add_left_eq_sub]
  have pos : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,← sub_div,eq,cancel,
    abs_div,abs_of_pos pos,div_le_iff₀ pos,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have e := (abs_sub _ _).trans (add_le_add (sum_abs (V \ F) f hf) (sum_abs (F \ V) f hf))
  apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
  rw [Finset.card_sdiff_comm count.symm,exits]
  have h : (4:ℝ)*u*excess F g ≤ F.card := by exact_mod_cast edge
  linarith only [h]

#print axioms choose
#print axioms move
end ConcreteF.RayLaw
