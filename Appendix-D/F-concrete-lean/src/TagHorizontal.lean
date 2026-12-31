import TagMerge

/-! One common family of constant translation witnesses on the horizontal chart. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ConcreteF.TriEnergy.Signed (moveConst atCore)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {x : ℕ} (o : Offer T x)

def joint := halfPair (o.y 0) (o.y 1)
def narrowest := max (o.w 0) (o.w 1)
def jointLevel (x : ℕ) := Regular.level x loss / 2

theorem chosen_width (i : Fin 2) : o.w i ≤ narrowest o := by
  fin_cases i
  · exact le_max_left _ _
  exact le_max_right _ _

theorem joint_motion {n : ℕ} (depth : ∀ j, n ≤ jump 620000 (o.w j)) :
    Family T (joint o) (singles moveConst (sites o.s) n (narrowest o)) (tolerance x) := by
  have ok (i : Fin 2) (v : ↥(sites o.s)) : singles moveConst (sites o.s) n (narrowest o) v ⊆
      Regular.tests (jump 620000) o.s (o.w i) i v := by
    have pos := primeP_prime.pos.trans_le (o.big.trans ((E.grows _).trans (o.earlier i)))
    exact (Signed.add_mono _ _ (depth i) pos (chosen_width o i)).trans Finset.subset_union_left
  exact half_family (o.family 0) (o.family 1) (ok 0) (ok 1)

theorem joint_seen {i : Fin 2} {v : ↥(sites o.s)} {p : T.Active} (h : SeenAt o i v p) :
    jointLevel x ≤ atCore T (joint o v) p := by
  have a : 0 ≤ atCore T (o.y 0 v) p := (o.family 0).pos v _
  have b : 0 ≤ atCore T (o.y 1 v) p := (o.family 1).pos v _
  change Regular.level x loss / 2 ≤ (1/2:ℝ)*(atCore T (o.y 0 v) p + atCore T (o.y 1 v) p)
  unfold SeenAt at h
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] at h <;> linarith only [a,b,h]

theorem joint_tag {v : ↥(labels o)} {p : T.Active} (h : tag o v p) :
    ∃ j : ↥(sites o.s), j.val = Sum.inr v.val ∧ jointLevel x ≤ atCore T (joint o j) p := by
  obtain ⟨i,j,e,hit⟩ := h.2.2.1
  exact ⟨j,e,joint_seen o hit⟩

#print axioms joint_motion
#print axioms joint_tag
end ConcreteF.Windows.Initial
