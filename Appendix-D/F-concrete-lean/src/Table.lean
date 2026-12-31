import MotionOps
import LocalEightArray
import FRAvg

/-!
# A finite table with an exact action on the position coordinate

This is the device used in §6, up to and including equation (6.2).
Only a finite set of rows and positions is tested. A move acts on both
the visible supports and the arguments of a reading. No stationarity of
the initial array or closure of the marked family is used.
-/
open Set
open scoped Classical BigOperators
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF

abbrev Posn (k : Type*) [Field k] := Equiv.Perm (RatFunc k)

structure Table (k : Type*) [Field k] where
  n : ℕ
  weights : Fin n → ℝ
  nn : ∀ i, 0 ≤ weights i
  source : Fin n → RatFunc k → Fin 4
  core : Finset (Posn k)
  nonempty : core.Nonempty

variable {k : Type*} [Field k]

namespace Table

variable (T : Table k)

/-- The action is a genuine permutation on the entire position variable.
An identity about a moved observable can be used on any finite list of
positions where the needed tests have been included. -/
abbrev Point := Posn k × Fin T.n

abbrev Active := ↥T.core × Fin T.n

def act (g : Posn k) : Equiv.Perm T.Point :=
  (Equiv.mulLeft g).prodCongr (Equiv.refl _)

def read (s : T.Point) (z : RatFunc k) := T.source s.2 (s.1⁻¹ z)

theorem read_act (g : Posn k) (s : T.Point) (z : RatFunc k) :
    T.read (T.act g s) z = T.read s (g⁻¹ z) := by
  change T.source s.2 ((g*s.1)⁻¹ z) = _
  rw [mul_inv_rev]
  rfl

theorem read_pull (g : Posn k) (s : T.Point) (z : RatFunc k) :
    T.read (T.act g⁻¹ s) z = T.read s (g z) := by rw [read_act,inv_inv]

theorem act_mul (g h : Posn k) : T.act (g*h) = T.act g * T.act h := by
  apply Equiv.ext
  rintro ⟨x,i⟩
  change ((g*h)*x, i) = (g*(h*x), i)
  rw [mul_assoc]

theorem act_one : T.act 1 = 1 := by
  apply Equiv.ext
  rintro ⟨x,i⟩
  change ((1 : Posn k)*x, i) = (x, i)
  rw [one_mul]

def vol (s : T.Point) := T.weights s.2 / T.core.card

theorem vol_act (g : Posn k) (s : T.Point) : T.vol (T.act g s) = T.vol s := rfl

def wt (s : T.Active) := T.vol (s.1.val, s.2)
def colors (s : T.Active) := T.read (s.1.val, s.2)

theorem wt_nn (s : T.Active) : 0 ≤ T.wt s :=
  div_nonneg (T.nn _) (Nat.cast_nonneg _)

/-- Mass of a predicate on a finite family of slices, always with the
same normalization by the original core size. -/
def charge (U : Finset (Posn k)) (P : T.Point → Prop) : ℝ :=
  (∑ g ∈ U, mass T.weights (fun i => P (g,i))) / T.core.card

theorem charge_eq (P : T.Point → Prop) :
    T.charge T.core P = mass T.wt (fun i => P (i.1.val,i.2)) := by
  unfold charge mass
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_attach]
  simp only [Finset.sum_div,wt,vol,div_mul_eq_mul_div, Finset.attach_eq_univ]

theorem change_position (g : Posn k) (U : Finset (Posn k)) (P : T.Point → Prop) :
    T.charge (U.image (fun h => g*h)) P =
    T.charge U (fun s => P (T.act g s)) := by
  unfold charge
  rw [Finset.sum_image]
  · rfl
  exact (Equiv.mulLeft g).injective.injOn

/-- The error for an outgoing change of core is paid only on the
discarded slices. Each slice needs a bound on this event, not on the
total mass of the table. -/
theorem remove_slices (P : T.Point → Prop) {U : Finset (Posn k)} {L : ℝ}
    (h : ∀ g ∈ T.core \ U, mass T.weights (fun i => P (g,i)) ≤ L) :
    T.charge T.core P ≤ T.charge (T.core ∩ U) P +
      (↑(T.core \ U).card * L) / T.core.card := by
  let q (g : Posn k) := mass T.weights (fun i => P (g,i))
  have b : ∑ g ∈ T.core \ U, q g ≤ (↑(T.core \ U).card * L) := by
    refine (Finset.sum_le_sum h).trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [charge,charge, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_inter_add_sum_sdiff T.core U q]
  exact add_le_add le_rfl b

/-- Each slice identity is only required on the finite test list. -/
def tests (w : k) (d : ℕ) : Prop :=
  ∀ g ∈ (pool w d).image₂ (· * ·) T.core,
    ArrayLaw (opSet w d) T.weights (fun i => T.read (g,i))

theorem tests.on_core {w : k} {d : ℕ} (h : T.tests w d) {g : Posn k} (hg : g ∈ T.core) :
    ArrayLaw (opSet w d) T.weights (fun i => T.read (g,i)) :=
  h g (Finset.mem_image₂.mpr ⟨1,mem_pool.mpr (small.one w d),g,hg,one_mul g⟩)

theorem law {w : k} {d : ℕ} (h : T.tests w d) : ArrayLaw (opSet w d) T.wt T.colors := by
  intro t ht
  change mass T.wt (fun i => seen t (T.read (i.1.val,i.2))) = H t
  rw [← T.charge_eq (fun s => seen t (T.read s))]
  have c : (T.core.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr T.nonempty).ne'
  rw [charge,Finset.sum_congr (Finset.Subset.antisymm (Finset.Subset.refl _) (Finset.Subset.refl _))
    (fun g hg => tests.on_core T h hg t ht),Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ c]

end Table

theorem direct_array {S : Finset (RatFunc k)} (hs : decomposed S) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (χ : Fin n → RatFunc k → Fin 4),
      (∀ i, 0 ≤ w i) ∧ ArrayLaw S w χ := by
  obtain ⟨n,c,w,p,e⟩ := finite_input hs
  refine ⟨n,w,fun i => (c i).val,p,fun t ht => ?_⟩
  rw [← e _ ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * flag (seen t (c i).val) = if seen t (c i).val then w i else 0
  simp [flag,mul_ite]

theorem translated_test {S : Finset (RatFunc k)} {I : Type*} [Fintype I] {wt : I → ℝ}
    {χ : I → RatFunc k → Fin 4} (h : ArrayLaw S wt χ)
    {w : k} {d n : ℕ} {g : Posn k} (hg : small w n g)
    (inc : opSet w (n+n+d+12) ⊆ S) :
    ArrayLaw (opSet w d) wt (fun i => χ i ∘ ⇑(g⁻¹)) := by
  intro t ht
  have sub : t.image ⇑(g⁻¹) ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact inc (hg.inv_act (ht hy))
  rw [← hg.inv.height_image t, ← h _ sub]
  unfold mass
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [seen_image, Finset.coe_image, Set.image_comp]

/-- A decomposition on a sufficiently deep set supplies all marginals
at every requested group position and on the original core. -/
theorem table_of_depth {w : k} {d n : ℕ}
    (F : Finset (Posn k)) (hn : F.Nonempty) (hF : ∀ g ∈ F, small w n g)
    (de : decomposed (opSet w ((d+n+4)+(d+n+4)+d+12))) :
    ∃ T : Table k, T.core = F ∧ T.tests w d := by
  obtain ⟨m,a,c,p,e⟩ := direct_array de
  refine ⟨⟨m,a,p,c,F,hn⟩,rfl,?_⟩
  intro h hh
  obtain ⟨g,hg,f,hf,rfl⟩ := Finset.mem_image₂.mp hh
  exact translated_test e ((mem_pool.mp hg).mul (hF f hf)) (Finset.Subset.refl _)

#print axioms direct_array
#print axioms table_of_depth
#print axioms Table.law
#print axioms Table.read_pull
#print axioms Table.remove_slices
end ConcreteF
