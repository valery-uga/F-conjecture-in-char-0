import StarsExclusion
import StarsScalarGap
import FluctuationDepth

/-! # Isolating the distinguished row for the quartet argument -/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row

variable {k H J Y : Type*} [Field k] [Fintype H] [Fintype J] [Fintype Y]

def other (i : H) : Finset H := Finset.univ.erase i
def otherRow (r : H → k) (i : H) (j : ↥(other i)) := r j.val

theorem other_card (i : H) :
    Fintype.card ↥(other i) + 1 = Fintype.card H := by
  rw [Fintype.card_coe,other,Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]

theorem other_size (i : H) : Fintype.card ↥(other i) ≤ Fintype.card H :=
  (Nat.le_succ _).trans_eq (other_card _)

theorem other_ne {r : H → k} (hr : Function.Injective r) {i : H} (hi : r i = 0)
    (j : ↥(other i)) : otherRow r i j ≠ 0 :=
  fun eq => (Finset.mem_erase.mp j.property).1 (hr (eq.trans hi.symm))

omit [Field k] in
theorem other_inj {r : H → k} (hr : Function.Injective r) (i : H) :
    Function.Injective (otherRow r i) := hr.comp Subtype.val_injective

theorem other_sum (i : H) (F : H → ℝ) :
    (∑ j : ↥(other i), F j.val) + F i = ∑ j, F j := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach, other,
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

/-- All three colors 0,1,2 occur on the distinguished row. An
inactive point also occurs on a different row. -/
structure Exception (W : J → Witness H k) (r : H → k) (i : H) (j : J) : Prop where
  zero : r i = 0
  named : ∀ c : Fin 4, c ≠ 3 → ∃ t, (W t).r = i ∧ (W t).c = c
  other : (W j).r ≠ i
  inactive : (W j).c = 0

variable {T : Table k} {U : Finset (Posn k)}
    {o v h : RatFunc k} {r : H → k} {p : Paint}
    {w : k} {s m d : ℕ} {f : T.Point → ℝ} {α : ℝ}
    {W : J → Witness H k} {S : Y → Spot H k}

def painting (T : Table k) (U : Finset (Posn k)) (p : Paint) :=
  fun b : T.Rows U => p.val ∘ T.χ U b

def whole (T : Table k) (U : Finset (Posn k)) (o v h : RatFunc k) (p : Paint)
    {D : Finset k} (q : ↥D → ℝ) :=
  profile Subtype.val (color T U o v h id p) q

theorem whole_bounds {D : Finset k} {q : ↥D → ℝ} (hq : IsLaw q) :
    ∀ y c b, whole T U o v h p q y c b ∈ Set.Icc (0:ℝ) 1 :=
  profile_Icc _ _ _ hq

theorem stable_perturb (input : Inputs w d s α o v h r W S)
    {q : ↥(scalars w m) → ℝ} (sm : s ≤ m)
    (st : Stable T U (color T U o v h r p) (density T U f) Subtype.val q
      (scalars w (P m)) (Sc.eps α (Fintype.card H)))
    (i : H) (hi : r i = 0) (u : Fluct.RowSample ↥(other i)
      (scalars w m) (Sc.changes α (Fintype.card H))) (j : ↥(other i)) (c : Fin 4) :
    let t := Fluct.rowPerturb (otherRow r i) (scalars w m) u j
    let a := fun (y z : k) => wgt (density T U f) (fun b =>
          (mass q (fun x => painting T U p b (o + RatFunc.C y*v + RatFunc.C (z+x.val)*h) = c)
            - whole T U o v h p q y c b)^2)
    let e := 5*Sc.eps α (Fintype.card H)
    a 0 t.1 ≤ e^2 ∧ a 0 t.2.1 ≤ e^2 ∧ a (otherRow r i j) t.2.2 ≤ e^2 := by
  have cap : Fintype.card ↥(other i) ≤ m := (other_size i).trans (input.many.trans sm)
  have hr (j : ↥(other i)) : RatFunc.C (otherRow r i j) ∈ opSet w m :=
    opSet_mono _ sm (input.r_small j.val)
  have small (x : k) (hx : x ∈ scalars w m) : RatFunc.C x ∈ opSet w m := scalar_iff.mp hx
  obtain ⟨t₁,t₂,t₃⟩ := Fluct.rowPerturb_small (input.seed.trans sm)
    cap hr small (input.changes.trans sm) u j
  dsimp only
  rw [← hi]
  exact ⟨st i c _ (scalar_iff.mpr t₁),st i c _ (scalar_iff.mpr t₂),st j.val c _ (scalar_iff.mpr t₃)⟩

omit [Fintype J] in
theorem high_witness {D : Finset k} {q : ↥D → ℝ} (hq : IsLaw q) {i : H} {j : J}
    (ex : Exception W r i j)
    (b : T.Rows U) (high : High W (Sc.a α) (Sc.Θ α)
      (freq (profile Subtype.val (color T U o v h r p) q) b)) :
    let pr := whole T U o v h p q
    let a := Sc.a α
    let l : ↥(other i) := ⟨(W j).r,Finset.mem_erase.mpr ⟨ex.other,Finset.mem_univ _⟩⟩
    a ≤ pr 0 0 b ∧ a ≤ pr 0 1 b ∧ a ≤ pr 0 2 b ∧ a ≤ pr (otherRow r i l) 0 b ∧
      (Sc.Θ α:ℝ)-1 ≤ ∑ t, pr (otherRow r i t) 3 b := by
  intro pr a l
  have named (t : J) : a ≤ pr (r (W t).r) (W t).c b := high.1 t
  have base (c : Fin 4) (hc : c ≠ 3) : a ≤ pr 0 c b := by
    obtain ⟨t,et,ct⟩ := ex.named c hc
    have e := named t
    rwa [et,ex.zero,ct] at e
  refine ⟨base 0 (by decide),base 1 (by decide),base 2 (by decide),?_,?_⟩
  · have e := named j
    rw [ex.inactive] at e
    exact e
  have heavy : (Sc.Θ α:ℝ) < ∑ t, pr (r t) 3 b := high.2
  rw [← other_sum i] at heavy
  have hi : pr (r i) 3 b ≤ 1 := (whole_bounds (T:=T) (U:=U) (o:=o) (v:=v) (h:=h) (p:=p) hq _ _ _).2
  change (Sc.Θ α:ℝ)-1 ≤ ∑ t : ↥(other i), pr (r t.val) 3 b
  linarith only [heavy,hi]

theorem profile_error {α : ℝ} (ha : α ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) :
    3*(Sc.changes α n:ℝ)⁻¹ + 3*(5*Sc.eps α n) ≤ 16*Sc.eps α n := by
  have h := Sc.changes_bound ha n
  rw [div_eq_mul_inv] at h
  linarith only [h,Sc.eps_pos ha n]

#print axioms other_sum
#print axioms stable_perturb
#print axioms high_witness
end ConcreteF.Row
