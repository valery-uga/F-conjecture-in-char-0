import FRPoleAffine
import TableExpanded

/-!
# Applying the sparse estimate to the finite table

For each pair of distinct simultaneous lifts, the same group element
acts on all pieces which are eligible at that pair. A simultaneous sample
of constants costs at most twice its line bound on the enlarged core.
-/

open scoped Classical BigOperators
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Final.PoleData ConcreteF.Motions
noncomputable section
namespace ConcreteF.Table

variable {k V A : Type*} [Field k] [Fintype V] [Fintype A] [CommRing A]
    (T : Table k) {w : k} {d : ℕ}

/-- Colors at constants in the active naming p. -/
def constantAt (p : Paint) (i : T.Active) (b : k) : Fin 4 :=
  p.val (T.colors i (RatFunc.C b))

def poleNaming (p : Paint) (i : T.Active) : Prop :=
  T.constantAt p i 0 = 2 ∧ T.constantAt p i 1 = 3 ∧ p.val (T.colors i RatFunc.X) = 1

omit [Fintype A] [CommRing A] in
private theorem expanded_hits (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (u : A → k) (mem : ∀ a, RatFunc.C (u a) ∈ opSet w d) (p : Paint)
    {N : ℕ} (x y : Fin N → A) :
    mass (T.W (T.expand w d)) (fun i =>
      hit (fun a => p.val (T.χ (T.expand w d) i (RatFunc.C (u a))) = 2) x ∧
      hit (fun a => p.val (T.χ (T.expand w d) i (RatFunc.C (u a))) = 3) y ∧
      p.val (T.χ (T.expand w d) i RatFunc.X) = 1) ≤ 4 * (N:ℝ) := by
  let g := Sum.elim x y
  let f (j : Fin N ⊕ Fin N) := RatFunc.C (u (g j))
  have line (j) : runs 0 1 (f j) := ⟨u (g j),by simp [f]⟩
  have sec (j) : isSection (f j) := ⟨0,u (g j),by simp [f,lin]⟩
  have sx : isSection (RatFunc.X : RatFunc k) := ⟨1,0,by simp [lin]⟩
  have bound := T.expanded_line h size f (fun j => mem (g j)) (opSet_X w d) line sec sx
  refine le_trans (mass_mono (T.W_nn _) ?_) (bound.trans_eq ?_)
  · rintro i ⟨⟨j,hj⟩,⟨l,hl⟩,hi⟩
    apply allActive_of_paint p
    exact ⟨⟨none,hi⟩,⟨some (Sum.inl j),hj⟩,⟨some (Sum.inr l),hl⟩⟩
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  ring

/-- The sparse mass bound applies at all places at once. No factor
for the ring sizes or the number of places occurs. -/
theorem pole_sparse (h : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (u : A → k) (hu : Function.Injective u) (mem : ∀ a, RatFunc.C (u a) ∈ opSet w d)
    (hsmall : ∀ a b, (e : a ≠ b) → small w d (PoleData.affine (u a) (u b) (hu.ne e)))
    (p : Paint) (S : V → T.Active → Prop)
    (named : ∀ v i, S v i → T.poleNaming p i)
    (disj : ∀ i v v', S v i → S v' i → v = v')
    (R : V → Type*) [∀ v, CommRing (R v)] [∀ v, Nontrivial (R v)]
    [∀ v, Fintype (R v)] (π : ∀ v, A →+* R v)
    (surj : ∀ v, Function.Surjective (π v))
    (rare : ∀ v, nonunitRate (R v) ≤ 1/2)
    {N : ℕ} (n : 0 < N) {θ : ℝ} (ht : θ ≤ 1 / (N:ℝ)) :
    (∑ v, mass T.wt (fun i => S v i ∧ lowColors (residueRatio (π v))
      (goodRatio (π v) u (T.constantAt p i)) θ)) ≤ 32 / (N:ℝ) := by
  let U := T.expand w d
  let Y (i : T.Rows U) (a : A) := p.val (T.χ U i (RatFunc.C (u a)))
  let out (i : T.Rows U) := p.val (T.χ U i RatFunc.X) = 1
  apply sparse_transport T.wt T.wt_nn (T.W U) (T.W_nn U) S disj R π surj rare
    u (T.constantAt p) Y out n ht _ (T.expanded_hits h size u mem p)
  intro a b e
  let g := PoleData.affine (u a) (u b) (hu.ne e)
  have hg : small w d g := hsmall a b e
  let f := T.inject hg
  refine ⟨f,f.injective,fun i => (T.inject_wt hg i).symm.le,?_⟩
  intro i v _ s
  have eq (t : A) : Y (f i) t = T.constantAt p i ((u t-u a)/(u b-u a)) := by
    simp only [Y,constantAt,f,U,T.inject_color,g,affine_inverse_constant]
  obtain ⟨ha,hb,tx⟩ := named v i s
  refine ⟨?_,?_,?_,eq⟩
  · rw [eq,sub_self,zero_div]
    exact ha
  · rw [eq,div_self (sub_ne_zero.mpr (hu.ne e).symm)]
    exact hb
  unfold out f U
  rw [T.inject_color]
  change p.val (T.colors i ((PoleData.affine (u a) (u b) (hu.ne e))⁻¹ RatFunc.X)) = 1
  rw [affine_inverse_X]
  exact tx

#print axioms pole_sparse
end ConcreteF.Table
