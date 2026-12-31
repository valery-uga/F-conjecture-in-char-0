import ConfineJoint

/-!
# A common window for two names of each endpoint color

The four pair constructions are made in order. At each stage the
continuation already pays for the remaining pairs. This includes all
the relevant off-line tests on the original bounded list, even for
a pair whose witnesses are chosen last.
-/
open scoped Classical
open ExplicitCurve
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono width width_mono driftRate)
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.TwoCenter (dilation)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 1000000
set_option maxRecDepth 4100
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Points := Fin 2 → RatFunc Ground
abbrev Edge := Fin 2 × Fin 2

structure Data (T : Table Ground) (W : T.Active → Prop) (u n : ℕ)
    (o h : RatFunc Ground) (y z : Points) where
  x : RatFunc Ground
  b : RatFunc Ground
  l : RatFunc Ground
  p : Paint
  nonzero : l ≠ 0
  outside : ¬runs o h x
  left : ∀ i, runs o h (y i)
  right : ∀ i, runs o h (z i)
  diffY : y 0 ≠ y 1
  diffZ : z 0 ≠ z 1
  px : x ∈ sectionPlane b l
  py : ∀ i, y i ∈ sectionPlane b l
  pz : ∀ i, z i ∈ sectionPlane b l
  hx : x ∈ opSet omegaK u
  hy : ∀ i, y i ∈ opSet omegaK u
  hz : ∀ i, z i ∈ opSet omegaK u
  cx : ∀ i, W i → p.val (T.colors i x) = 1
  cy : ∀ i, W i → ∀ j, p.val (T.colors i (y j)) = 2
  cz : ∀ i, W i → ∀ j, p.val (T.colors i (z j)) = 3
  confined : ∀ i, W i → ∀ a ∈ opSet omegaK n, a ∈ sectionPlane b l →
    (p.val (T.colors i a) = 2 ∨ p.val (T.colors i a) = 3) → runs o h a

def namedLevel (α : ℝ) := (α^3/2^15)/4
def PairCoverage (T : Table Ground) (W : T.Active → Prop) (y z : Points) (k : Edge)
    (s d : ℕ) (α η : ℝ) :=
  ∃ f : Fin 2 → T.Point → ℝ,
    mass T.wt (fun i => W i ∧ ∀ j, f j (row T T.core i) < namedLevel α) < α ∧
    ∀ j, UnitVector T (f j) ∧ Near T (f j) (dilation (centers (y k.1) (z k.2) j))
      (sites s) (width s) d η

variable {T : Table Ground} {W : T.Active → Prop} {o h : RatFunc Ground}
    {y z : Points} {u n d A : ℕ} {α η : ℝ}
    (spec : Data T W u n o h y z)
include spec

theorem choose_pair (K : Size) (i : Edge)
    (big : primeP ≤ A) (base : CRT.scalarBound primeP ≤ A) (low : u ≤ A)
    (ha : 0 < α) (ht : α ≤ 1) (he : 0 < η) (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 2 K A+4 ≤ n) (cap : n ≤ d) :
    ∃ c, A ≤ c ∧ K c ≤ H 2 K A ∧
      ∀ s e, c ≤ s → e ≤ K c → PairCoverage T W y z i s e α η := by
  have more := low.trans ((H 1 K).grows A)
  have hm := opSet_mono omegaK more
  have l := (Nat.add_le_add_right (levels_mono (by decide : 1 ≤ 2) K A) 4).trans lim
  have sub (j) (hj : W j) : named T omegaK (H 1 K A) spec.p spec.x (y i.1) (z i.2) j :=
    named_of_line spec.outside (spec.left _) (spec.right _) spec.px (spec.py _) (spec.pz _)
      (hm spec.hx) (hm (spec.hy _)) (hm (spec.hz _)) l (spec.cx j hj)
      (spec.cy j hj _) (spec.cz j hj _) (spec.confined j hj)
  obtain ⟨a,c,aa,ac,cc,f,miss,control⟩ := subevent_sides K big base ha ht he tol
    test ex (l.trans cap) spec.nonzero spec.px (spec.py _) (spec.pz _) (hm spec.hx)
    (hm (spec.hy _)) (hm (spec.hz _)) sub
  have lc := (E.grows _).trans ac
  refine ⟨c,aa.trans lc,(K.mono cc).trans (append_bound 1 K A),?_⟩
  intro s e cs le
  refine ⟨f,miss,fun j => ?_⟩
  obtain ⟨fin,pos,unit,norm,_,dr⟩ := control j
  have r : Near T (f j) (dilation (centers (y i.1) (z i.2) j))
      (sites a) (width a) (K c) η := dr
  have az := lc.trans cs
  exact ⟨⟨fin,pos,unit,norm⟩,r.weaken (sites_mono az) (width_mono (big.trans aa) az) le le_rfl⟩

def plan (K : Size) (j : ℕ) := repeatFn (H 2).run j K

theorem simultaneous (K : Size) (L : List Edge)
    (big : primeP ≤ A) (base : CRT.scalarBound primeP ≤ A) (low : u ≤ A)
    (ha : 0 < α) (ht : α ≤ 1) (he : 0 < η) (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : plan K L.length A+4 ≤ n) (cap : n ≤ d) :
    ∃ c, A ≤ c ∧ K c ≤ plan K L.length A ∧
      ∀ i ∈ L, PairCoverage T W y z i c (K c) α η := by
  induction L generalizing A with
  | nil => exact ⟨A,le_rfl,le_rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨b,ab,price,f⟩ := choose_pair spec (plan K L.length) i big base low ha ht he tol
      test ex lim cap
    obtain ⟨c,bc,kc,g⟩ := ih (big.trans ab) (base.trans ab) (low.trans ab)
      (tol.trans (Nat.cast_le.mpr ab)) ((Nat.add_le_add_right price 4).trans lim)
    refine ⟨c,ab.trans bc,kc.trans price,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact f _ _ bc kc
    exact g _ mem

theorem four (K : Size)
    (big : primeP ≤ A) (base : CRT.scalarBound primeP ≤ A) (low : u ≤ A)
    (ha : 0 < α) (ht : α ≤ 1) (he : 0 < η) (tol : (driftRate α η)⁻¹ ≤ A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 3 K A+4 ≤ n) (cap : n ≤ d) :
    ∃ c, A ≤ c ∧ K c ≤ H 3 K A ∧ ∀ i, PairCoverage T W y z i c (K c) α η := by
  let L := (Finset.univ : Finset Edge).toList
  have nL : L.length = 4 := by simp [L,Edge]
  have large := Windows.Regular.p100 big
  have m : L.length ≤ count A := (show L.length ≤ A+1 by omega).trans (count_ge A)
  have p : plan K L.length A ≤ H 3 K A := repeat_level (H 2) (srefl _) m A
  obtain ⟨c,ac,kc,f⟩ := simultaneous spec K L big base low ha ht he tol test ex
    ((Nat.add_le_add_right p 4).trans lim) cap
  exact ⟨c,ac,kc.trans p,fun i => f i (by simp [L])⟩

#print axioms choose_pair
#print axioms four
end ConcreteF.Confine
