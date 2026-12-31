import PencilTriple
import PencilTrianglesAny
import RayChosen

/-!
# One common window for finitely many triangles

Before taking the good side of the first triangle, charge a continuation
for all remaining triangles. Its returned scalar depth therefore contains
every test needed at the final selected window. All losses and drift
requests are fixed before this induction.
-/
open scoped Classical NumberField
open ExplicitCurve
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart (Bdd)
open ConcreteF.JointWindow (Near UnitVector)
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1500000
set_option maxRecDepth 4540
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {u d A B : ℕ} {K : Size} {α η : ℝ} {T : Table Ground}

def plans (K : Size) (n : ℕ) := repeatFn (H 3).run n K

theorem plan_price {n : ℕ} (h : n ≤ count A) :
    plans K n A ≤ H 4 K A := repeat_level (H 3) (srefl K) h A

theorem plan_grows (K : Size) (i A : ℕ) : A ≤ plans K i A :=
  (plans K i).grows _

theorem absorb (K : Size) (high : 100 ≤ A) (low : u ≤ A) :
    H 1 K A + 3*u + 22 ≤ H 2 K A := by
  have a := (H 1 K).grows A
  have e : H 1 K A + 3*u + 22 ≤ P (H 1 K A) :=
    (show H 1 K A + 3*u + 22 ≤ 4*H 1 K A+40 by omega).trans (RayStage.fit (high.trans a))
  have pe : P (H 1 K A) ≤ H 1 K (H 1 K A) :=
    (Budget.ground_le_E _).trans ((Budget.E_le_level 1 _).trans
      ((H 1).mono (show ExplicitCurve.identity ≤ K from K.grows) _))
  have two := two_le_count A
  have upper := ((H 1).pays (H 1 K) A).trans
    (repeat_level (H 1) (srefl K) two A)
  exact e.trans (pe.trans ((repeat_size (H 1 K) (H 1 K) (srefl _) two (le_refl A)).trans upper))

def Ready (T : Table Ground) (x y z : Pt Ground) (a d : ℕ) (α η : ℝ) :=
  ∃ f : Side x y z → T.Point → ℝ,
    mass T.wt (fun i => rowEvent T x y z i ∧
      ∀ j, f j (row T T.core i) < (α^3/2^16)/4) < α ∧
    ∀ j, UnitVector T (f j) ∧
      Near T (f j) (rowOp (line j).2 (line j).1) (sites a) (width a) d η

theorem choose_one (K : Size) (big : primeP ≤ A) (degree : primeP ≤ u+4)
    (base : scalarBound (u+4) ≤ A) (flat : scalarBound primeP ≤ A) (input : u ≤ A)
    {x y z : Pt Ground} (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 3 K A + 3*u + 30 ≤ d) :
    ∃ b, A ≤ b ∧ K b ≤ H 3 K A ∧
      ∀ z' e, b ≤ z' → e ≤ K b → Ready T x y z z' e α η := by
  have old := levels_mono (by decide : 1 ≤ 3) K A
  obtain ⟨a,b,aa,ab,be,f,cov,spec⟩ := any_sides K big degree base flat input hx hy hz
    ha ha1 he tol test expanded (by omega)
  have bb := (E.grows a).trans ab
  refine ⟨b,aa.trans bb,(K.mono (be.trans (absorb K ((by decide : 100 ≤ 256).trans (Windows.Price.large big)) input))).trans
    (append_bound 2 K _),?_⟩
  intro z' e zb ek
  refine ⟨f,cov,fun i => ?_⟩
  obtain ⟨fin,pos,unit,norm,_,moves⟩ := spec i
  have h : Near T (f i) (rowOp (line i).2 (line i).1) (sites a) (width a) (K b) (4*(η/4)) :=
    moves
  have az := bb.trans zb
  exact ⟨⟨fin,pos,unit,norm⟩,h.weaken (sites_mono az) (width_mono (big.trans aa) az) ek
    (by linarith)⟩

variable {I : Type} (x y z : I → Pt Ground)

theorem list_window (K : Size) (l : List I)
    (big : primeP ≤ A) (degree : primeP ≤ u+4) (base : scalarBound (u+4) ≤ A)
    (flat : scalarBound primeP ≤ A) (input : u ≤ A)
    (hx : ∀ i, Bdd omegaK u (x i)) (hy : ∀ i, Bdd omegaK u (y i))
    (hz : ∀ i, Bdd omegaK u (z i))
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : plans K l.length A + 3*u + 30 ≤ d) :
    ∃ c, A ≤ c ∧ K c ≤ plans K l.length A ∧
      ∀ i ∈ l, Ready T (x i) (y i) (z i) c (K c) α η := by
  induction l generalizing A with
  | nil => exact ⟨A,le_rfl,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨b,ab,cost,head⟩ := choose_one (plans K l.length) big degree base flat input
      (hx i) (hy i) (hz i) ha ha1 he tol test expanded lim
    obtain ⟨c,bc,kc,tail⟩ := ih (big.trans ab) (base.trans ab) (flat.trans ab)
      (input.trans ab) (tol.trans (Nat.cast_le.mpr ab))
      ((Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans lim)
    refine ⟨c,ab.trans bc,kc.trans cost,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact head _ _ bc kc
    exact tail _ mem

theorem common [Fintype I] (K : Size)
    (big : primeP ≤ A) (degree : primeP ≤ u+4) (base : scalarBound (u+4) ≤ A)
    (flat : scalarBound primeP ≤ A) (input : u ≤ A)
    (hx : ∀ i, Bdd omegaK u (x i)) (hy : ∀ i, Bdd omegaK u (y i))
    (hz : ∀ i, Bdd omegaK u (z i)) (few : Fintype.card I ≤ count A)
    (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η)
    (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (expanded : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 4 K A + 3*u + 30 ≤ d) :
    ∃ c, A ≤ c ∧ K c ≤ H 4 K A ∧ ∀ i, Ready T (x i) (y i) (z i) c (K c) α η := by
  let l := (Finset.univ : Finset I).toList
  have le : plans K l.length A ≤ H 4 K A := plan_price (by simpa [l] using few)
  obtain ⟨c,ac,cost,r⟩ := list_window x y z K l big degree base flat input hx hy hz
    ha ha1 he tol test expanded (by omega)
  exact ⟨c,ac,cost.trans le,fun i => r i (by simp [l])⟩

#print axioms choose_one
#print axioms list_window
#print axioms common
end ConcreteF.Pencil
