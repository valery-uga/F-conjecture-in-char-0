import TailRowSetup

/-! Continuation version of TagRowLocal. Only the depth of subsequent requests depends on the tail. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.TriEnergy.Signed (atCore moveConst)
open ConcreteF.TriEnergy.Positive (Family)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open ConcreteF.Windows
variable (K : ExplicitCurve.Size)
variable {T : Table Ground} {p u b j : ℕ} {α η : ℝ}

structure RowLocalTail (T : Table Ground) (j p u b : ℕ) (α η : ℝ) where
  s : ℕ
  big : primeP ≤ s
  r : ℕ
  low : E s ≤ r
  start : baseFee b ≤ r
  cap : rise K (j+8) r ≤ rise K (j+40) b
  f : ↥(sites s) → T.Point → ℝ
  family : Family T f (centered s r (rise K j r)) (8*η)
  cover : mass T.wt (fun i => childAt T p i ∧ ¬∃ v, rowLevel u ≤ atCore T (f v) i) ≤ 7*α

theorem row_local_tail (j : ℕ) (core : Core T) (big : primeP ≤ p) (le : p ≤ u) (later : u ≤ b)
    (la : LinearChild.loss u ≤ α) (ha : α ≤ 1) (he : LinearChild.loss b ≤ η)
    (room : rise K (j+40) b ≤ actionDepth) :
    Nonempty (RowLocalTail K T j p u b α η) := by
  obtain ⟨a⟩ := start_rows_tail K (η:=η) j core big le later la ha room
  obtain ⟨r,wr,cap,g,miss,results⟩ := a.expand K core big le later la ha he room
  choose y fam bad using results
  have h := big.trans le
  have large := (p100 a.big).trans (((E.grows _).trans a.low).trans wr)
  have dep : rise K j r + 1 ≤ rise K (j+8) r :=
    (Nat.add_le_add le_rfl (by decide : 1 ≤ 9)).trans (rise_prep K large (by omega))
  have nn := (LinearChild.pos (h.trans later)).trans_le he
  have both (i) := center_family a.big (a.low.trans wr) dep i
    (show 0 ≤ 2*η by positivity) (fam i)
  have combo := Initial.half_family (both 0) (both 1) (fun _ => Finset.Subset.refl _)
    (fun _ => Finset.Subset.refl _)
  rw [show 4*(2*η) = 8*η by ring] at combo
  refine ⟨⟨a.s,a.big,r,a.low.trans wr,a.start.trans wr,cap,_,combo,?_⟩⟩
  have z := mass_or T.wt_nn (mass_or T.wt_nn a.cover miss)
    (mass_or T.wt_nn (bad 0).le (bad 1).le)
  refine (mass_mono T.wt_nn ?_).trans (z.trans_eq (by ring))
  rintro i ⟨ev,no⟩
  by_cases old : ∃ k v, baseLevel u ≤ atCore T (a.f k v) i
  · rcases lt_or_ge (g (row T T.core i)) (E u:ℝ)⁻¹ with lo|hi
    · exact .inl (.inr ⟨ev.2,lo⟩)
    obtain ⟨k,v,hv⟩ := old
    have fail : missed T p (a.f k) g (y k) (baseLevel u) α i := by
      refine ⟨ev.2,⟨v,hv⟩,(base_level_bound h la ha).2.1.trans hi,?_⟩
      rintro ⟨l,hit⟩
      apply no
      refine ⟨l,?_⟩
      change rowLevel u ≤ (1/2:ℝ)*(atCore T (y 0 l) i + atCore T (y 1 l) i)
      have val := (row_level h la).trans hit
      have pos (z) : 0 ≤ atCore T (y z l) i := (fam z).pos l _
      fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one] at val <;> linarith only [pos 0,pos 1,val]
    right
    fin_cases k
    · exact .inl fail
    exact .inr fail
  exact .inl (.inl ⟨ev,old⟩)


#print axioms row_local_tail
end ConcreteF.Windows.Regular
