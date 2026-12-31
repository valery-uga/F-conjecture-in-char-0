import FolnerTableLoss

/-!
# Moving events within the finite core table

A left translation has a canonical partial bijection between its source
and target in the core. Complete this to a permutation of the core,
acting trivially on the sample index. It preserves weights everywhere.
Its color, position, and factorization identities below require that
the relevant intermediate positions are on the core.
-/

open Finset
open scoped Classical
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k : Type*} [Field k] (T : Table k)

def staysEquiv (g : Posn k) :
    {x : ↥T.core // g*x.val ∈ T.core} ≃ {x : ↥T.core // g⁻¹*x.val ∈ T.core} where
  toFun x := ⟨⟨g*x.val.val,x.property⟩,by
    change g⁻¹*(g*x.val.val) ∈ T.core
    rw [inv_mul_cancel_left]; exact x.val.property⟩
  invFun y := ⟨⟨g⁻¹*y.val.val,y.property⟩,by
    change g*(g⁻¹*y.val.val) ∈ T.core
    rw [mul_inv_cancel_left]; exact y.val.property⟩
  left_inv x := Subtype.ext (Subtype.ext (inv_mul_cancel_left _ _))
  right_inv y := Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _))

def shuffle (g : Posn k) : Equiv.Perm T.Active :=
  (T.staysEquiv g).extendSubtype.prodCongr (Equiv.refl _)

def back (g : Posn k) : Equiv.Perm T.Active := (T.shuffle g).symm

@[simp] theorem shuffle_back (g : Posn k) (s : T.Active) : T.shuffle g (T.back g s) = s :=
  (T.shuffle g).apply_symm_apply s

@[simp] theorem back_shuffle (g : Posn k) (s : T.Active) : T.back g (T.shuffle g s) = s :=
  (T.shuffle g).symm_apply_apply s

@[simp] theorem shuffle_row (g : Posn k) (s : T.Active) : (T.shuffle g s).2 = s.2 := rfl
@[simp] theorem back_row (g : Posn k) (s : T.Active) : (T.back g s).2 = s.2 := rfl
@[simp] theorem shuffle_wt (g : Posn k) (s : T.Active) : T.wt (T.shuffle g s) = T.wt s := rfl
@[simp] theorem back_wt (g : Posn k) (s : T.Active) : T.wt (T.back g s) = T.wt s := rfl

theorem shuffle_mass (g : Posn k) (Q : T.Active → Prop) :
    mass T.wt (fun s => Q (T.shuffle g s)) = mass T.wt Q :=
  Fintype.sum_equiv (T.shuffle g) _ _ (fun _ => rfl)

theorem back_mass (g : Posn k) (Q : T.Active → Prop) :
    mass T.wt (fun s => Q (T.back g s)) = mass T.wt Q :=
  Fintype.sum_equiv (T.back g) _ _ (fun _ => rfl)

theorem shuffle_wgt (g : Posn k) (Q : T.Active → ℝ) :
    wgt T.wt (fun s => Q (T.shuffle g s)) = wgt T.wt Q :=
  Fintype.sum_equiv (T.shuffle g) _ _ (fun _ => rfl)

theorem back_wgt (g : Posn k) (Q : T.Active → ℝ) :
    wgt T.wt (fun s => Q (T.back g s)) = wgt T.wt Q :=
  Fintype.sum_equiv (T.back g) _ _ (fun _ => rfl)

variable {g a b : Posn k} {s : T.Active} {w : k} {d : ℕ}

theorem shuffle_position_of_mem (hs : g*s.1.val ∈ T.core) :
    (T.shuffle g s).1.val = g*s.1.val := by
  change ((T.staysEquiv g).extendSubtype s.1).val = _
  exact congrArg Subtype.val (Equiv.extendSubtype_apply_of_mem (T.staysEquiv g) s.1 hs)

theorem back_position_of_mem (hs : g⁻¹*s.1.val ∈ T.core) :
    (T.back g s).1.val = g⁻¹*s.1.val := by
  let t : T.Active := (⟨_,hs⟩,s.2)
  have pos : g*t.1.val = s.1.val := mul_inv_cancel_left _ _
  have stay : g*t.1.val ∈ T.core := pos.symm ▸ s.1.property
  have eq : T.shuffle g t = s :=
    Prod.ext (Subtype.ext ((T.shuffle_position_of_mem stay).trans pos)) rfl
  rw [show T.back g s = t from (T.shuffle g).symm_apply_eq.mpr eq.symm]

theorem shuffle_position (hg : small w d g) (hs : s.1.val ∈ T.safeOut w d) :
    (T.shuffle g s).1.val = g*s.1.val :=
  T.shuffle_position_of_mem (safeOut_stays hg hs)

theorem back_position (hg : small w d g) (hs : s.1.val ∈ T.safeIn w d) :
    (T.back g s).1.val = g⁻¹*s.1.val :=
  T.back_position_of_mem (safeIn_stays hg hs)

theorem shuffle_colors (hg : small w d g) (hs : s.1.val ∈ T.safeOut w d) (z : RatFunc k) :
    T.colors (T.shuffle g s) z = T.colors s (g⁻¹ z) := by
  unfold colors
  rw [T.shuffle_position hg hs, T.shuffle_row]
  exact T.read_act g (s.1.val,s.2) z

theorem back_colors (hg : small w d g) (hs : s.1.val ∈ T.safeIn w d) (z : RatFunc k) :
    T.colors (T.back g s) z = T.colors s (g z) := by
  unfold colors
  rw [T.back_position hg hs, T.back_row]
  exact T.read_pull g (s.1.val,s.2) z

/-- In particular the middle position in the two-net diagram can be
recovered using a single permutation on every assigned place at once. -/
theorem back_factor (hg : small w d g) (ha : small w d a) (fac : g = a*b)
    (hs : s.1.val ∈ T.safeIn w d) :
    T.back a s = T.shuffle b (T.back g s) := by
  have eq : b * (T.back g s).1.val = (T.back a s).1.val := by
    rw [T.back_position hg hs,T.back_position ha hs,fac,mul_inv_rev,← mul_assoc,
      mul_inv_cancel_left]
  have stay : b * (T.back g s).1.val ∈ T.core := by
    rw [eq]; exact (T.back a s).1.property
  refine Prod.ext (Subtype.ext ?_) rfl
  exact (eq.symm.trans (T.shuffle_position_of_mem stay).symm)

theorem back_factor_apply (hg : small w d g) (ha : small w d a) (fac : g = a*b)
    (hs : s.1.val ∈ T.safeIn w d) :
    T.back b (T.back a s) = T.back g s := by
  rw [T.back_factor hg ha fac hs,T.back_shuffle]

#print axioms shuffle_mass
#print axioms back_mass
#print axioms shuffle_colors
#print axioms back_colors
#print axioms back_factor
#print axioms back_factor_apply

end ConcreteF.Table
