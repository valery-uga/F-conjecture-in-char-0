import LinearCombine

/-!
# The finite menu of child charts for a regular certificate

It suffices to take the ordered triples on the original list.
An additional index names the unchanged parent frame.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.Motions
open ConcreteF.SecondChart (Bdd Good gT Ordered sec)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1050000
set_option maxRecDepth 4400
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

abbrev Menu (p : ℕ) := ↥(points p) × ↥(points p) × ↥(points p)
variable {T : Table Ground} {p b u : ℕ}

def good (j : Menu p) := Good j.1.val j.2.1.val j.2.2.val
def frameOf (j : Menu p) := if a : good j then gT a else (1:Posn Ground)
def chart (j : Option (Menu p)) : Posn Ground := j.elim 1 frameOf

theorem selected (j : Menu p) (a : good j) : frameOf j = gT a := dif_pos a

theorem short (j : ↥(points p)) (le : p ≤ b) : Bdd omegaK b j.val :=
  ((mem_points _).mp j.property).mono le

theorem charts (le : p+5 ≤ u) (j : Option (Menu p)) : small omegaK u (chart j) := by
  cases j with
  | none => exact small.one _ _
  | some j =>
    change small omegaK u (frameOf j)
    unfold frameOf
    split
    · rename_i a
      exact (SecondChart.small_gT a (short _ le_rfl) (short _ le_rfl) (short _ le_rfl)).mono le
    exact small.one _ _

theorem number (large : 100 ≤ p) : Fintype.card (Menu p) ≤ P (P p) := by
  have m := Third.image_count large (1 : Posn Ground)
  rw [Finset.card_image_of_injective _ (Equiv.injective _)] at m
  unfold plane at m
  rw [Finset.card_image_of_injective _ Two.sec_injective] at m
  simp only [Menu,Fintype.card_prod,Fintype.card_coe]
  refine (Nat.mul_le_mul m (Nat.mul_le_mul m m)).trans ?_
  rw [←mul_assoc,←sq,←pow_succ]
  exact Row.Sc.pow_le_P (large.trans (P.grows _)) (by decide)

theorem populated (p : ℕ) : Nonempty (Menu p) := by
  obtain ⟨q⟩ := Support.populated p
  exact ⟨q.2⟩

def active (T : Table Ground) (j : Menu p) (i : T.Active) :=
  Cert (plane p) (T.colors i) ∧ Ordered (T.colors i) j.1.val j.2.1.val j.2.2.val

theorem choose (core : Core T) (room : p+9 ≤ actionDepth) (i : T.Active)
    (pos : 0 < T.wt i) (cert : Cert (plane p) (T.colors i)) : ∃ j : Menu p, active T j i := by
  obtain ⟨x,y,z,c,g⟩ := SecondChart.cert_distinct cert
    ((plane_depth p).trans (opSet_mono _ (by omega))) (core.law.lines T.wt_nn i pos)
  let X : ↥(points p) := ⟨x,c.mx⟩
  let Y : ↥(points p) := ⟨y,c.my⟩
  let Z : ↥(points p) := ⟨z,c.mz⟩
  rcases SecondChart.pick_ops g (core.law.quartets T.wt_nn i pos) (opSet_mono _ room)
    (short X le_rfl) (short Y le_rfl) (short Z le_rfl) c.seen with a|a|a
  · exact ⟨(X,Y,Z),cert,a⟩
  · exact ⟨(Y,X,Z),cert,a⟩
  exact ⟨(Z,Y,X),cert,a⟩

theorem branch (core : Core T) (big : primeP ≤ b) (old : p ≤ b)
    (grow : jump 104 b ≤ u) (paid : u ≤ actionDepth) (j : Menu p) :
    mass T.wt (fun i => active T j i ∧ ¬shared T u (frameOf j) i) ≤ 32*loss b := by
  by_cases ok : good j
  · have ub := ((jump 104).grows _).trans grow
    refine (mass_mono T.wt_nn ?_).trans (full core big ok (short _ old)
      (short _ old) (short _ old) grow paid)
    rintro i ⟨⟨base,ord⟩,missing⟩
    refine ⟨base.mono (plane_mono old),ord,fun hit => missing ?_⟩
    rw [selected j ok]
    exact ⟨base.mono (plane_mono (old.trans ub)),hit⟩
  have none (i) : ¬(active T j i ∧ ¬shared T u (frameOf j) i) := fun h => ok h.1.2.1
  simp only [mass,flag_false (none _),mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (by norm_num) (pos big).le

#print axioms choose
#print axioms branch
end ConcreteF.LinearChild
