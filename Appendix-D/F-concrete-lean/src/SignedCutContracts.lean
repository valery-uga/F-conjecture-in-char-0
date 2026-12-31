import SignedCutWindow
import VecClipPlaces

/-!
# Translation tests and normalizers at the selected places

The finite lists consist of all field parameters in the prescribed
windows through the indicated arithmetic depth. The dilation subgroup
acts on the translation group by scalar multiplication.
-/
open scoped Classical BigOperators
open ConcreteF.CRT ConcreteF.Motions ExplicitCurve RationalSections
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Signed

variable {k : Type*} [Field k]

structure Scales (act : k → Posn k) (D : kˣ → Posn k) : Prop where
  zero : act 0 = 1
  add : ∀ a b, act (a+b) = act a * act b
  scale : ∀ y a, D y * act a = act (y.val * a) * D y

def moveConst (a : k) : Posn k := translation (RatFunc.C a)

theorem moveConst_small {w a : k} {d : ℕ} (h : RatFunc.C a ∈ opSet w d) :
    small w d (moveConst a) := small_translation h

theorem row_motion (m c : k) : Scales moveConst (rowOp m c) := by
  refine ⟨?_,?_,?_⟩
  · apply Equiv.Perm.ext
    intro z
    simp [moveConst]
  · intro a b
    rw [moveConst,map_add,translation_add]
    rfl
  intro y a
  apply Equiv.Perm.ext
  intro f
  simp only [rowOp, rowMap, moveConst, Equiv.Perm.mul_apply, motion_apply,
    translation_apply, map_add, map_mul, Units.val_mk0, LabelHeight.sub_const]
  ring

theorem base_motion (m c : k) : Scales baseShift (rowOp m c) := by
  refine ⟨?_,baseShift_add,?_⟩
  · apply Equiv.Perm.ext
    intro z
    simp
  intro y a
  apply Equiv.Perm.ext
  intro f
  simp only [rowOp,rowMap,Equiv.Perm.mul_apply,motion_apply,baseShift_apply,
    Units.val_mk0,map_add,map_mul,LabelHeight.sub_const,LabelHeight.sub_comp,
    one_mul,mul_one,Units.val_inv_eq_inv_val,Units.val_one]
  have ny := y.ne_zero
  field_simp
  ring_nf

variable {act : Ground → Posn Ground} {D : Groundˣ → Posn Ground}
    {S A : Places} {x d n : ℕ} {t : ℝ}

def dTest (D : Groundˣ → Posn Ground) (S A : Places) (t : ℝ) (d : ℕ) :=
  (mulWin S A t d).image D

theorem dTest_mem {z : Posn Ground} :
    z ∈ dTest D S A t d ↔ ∃ y : Groundˣ,
      RatFunc.C (y:Ground) ∈ opSet omegaK d ∧ window A t (y.val-1) ∧
      window S 2 y.val ∧ D y = z := by
  simp only [dTest,Finset.mem_image,mem_mulWin,and_assoc]

theorem dTest_small {m : ℕ}
    (bound : ∀ y : Groundˣ, RatFunc.C (y:Ground) ∈ opSet omegaK d →
      small omegaK m (D y)) :
    ∀ y ∈ dTest D S A t d, small omegaK m y := by
  intro y hy
  obtain ⟨u,hu,_,_,rfl⟩ := dTest_mem.mp hy
  exact bound _ hu

theorem add_mono (act : Ground → Posn Ground) (S : Places) {m n d e : ℕ}
    (de : d ≤ e) (hm : 0 < m) (le : m ≤ n) :
    placeShifts act S d n ⊆ placeShifts act S e m := by
  intro a ha
  obtain ⟨z,hz,w,rfl⟩ := (placeShifts_mem _ _).mp ha
  exact (placeShifts_mem _ _).mpr ⟨z,opSet_mono _ de hz,fun v hv =>
    (w v hv).trans (inv_anti₀ (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr le)),rfl⟩

theorem fresh_contracts (scale : Scales act D)
    (hd : primeP ≤ d) (dx : d ≤ x) (hn : 0 < n) (nx : n ≤ x)
    (sub : A ⊆ S) (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x)
    (pt : (n:ℝ)⁻¹ ≤ t) :
    Contracts (placeShifts act A d (4*n)) (dTest D S A t (E (E x)))
      (placeShifts act S (E (E x)+1) n) := by
  intro y hy
  obtain ⟨z,hz,win,rfl⟩ := (placeShifts_mem _ _).mp hy
  have mm : z ∈ addWin A ((n:ℝ)⁻¹/4) d := by
    apply mem_addWin.mpr
    refine ⟨hz, fun v hv => (win _ hv).trans_eq ?_⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev,div_eq_mul_inv]
  obtain ⟨r,hr,sm⟩ := scalar_choice hd dx hn nx sub cap le_rfl pt mm
  have q := mem_addWin.mp sm
  exact Or.inr ⟨D r,Finset.mem_image_of_mem D hr,act (r.val*z),
    (placeShifts_mem _ _).mpr ⟨r.val*z,q.1,q.2,rfl⟩,scale.scale r z⟩

theorem Contracts.mono {L M U V W : Finset (Posn k)} (c : Contracts L M U)
    (md : M ⊆ V) (mu : U ⊆ W) : Contracts L V W := by
  intro y hy
  rcases c y hy with a|⟨x,hx,z,hz,eq⟩
  · exact Or.inl (md a)
  exact Or.inr ⟨x,md hx,z,mu hz,eq⟩

theorem Contracts.add_dilations {L M U : Finset (Posn k)} (c : Contracts L M U) :
    Contracts (L ∪ M) M U := by
  intro y hy
  exact (Finset.mem_union.mp hy).elim (c y) Or.inl

#print axioms row_motion
#print axioms base_motion
#print axioms fresh_contracts
end ConcreteF.TriEnergy.Signed
