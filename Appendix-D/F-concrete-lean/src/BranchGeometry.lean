import WeakExclusion
import Readings

/-!
# Detecting a positive side certificate before choosing a branch

Test confinement on precisely the list from RawStage. Supplementary
tests for the missing pole must be included in this list. An odd row
of positive weight gives a tricolored ordered triple. Either a side of
a tricolored triple passes the confinement test, or we already have
three positive off-side witnesses at the ordered triple.
-/
open scoped Classical
open RationalSections RationalSections.Rooted RationalSections.Blocks.IntegralHesse
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.Physical
noncomputable section
namespace ConcreteF.BranchGeometry
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem transpose_gen : ∀ i j l : Hesse, general i j l → general j i l :=
  by decide +kernel

private theorem rotate_gen : ∀ i j l : Hesse, general i j l → general l i j :=
  by decide +kernel

def transposed (t : TripleIndex) : TripleIndex :=
  ⟨(t.val.2.1,t.val.1,t.val.2.2),transpose_gen _ _ _ t.property⟩
def rotated (t : TripleIndex) : TripleIndex :=
  ⟨(t.val.2.2,t.val.1,t.val.2.1),rotate_gen _ _ _ t.property⟩

variable (Q : Scales) (T : Table Ground) (n : ℕ)

def vertices (p : Q.Draw) := globalPt Q.G zetaO (fun v => (p v).val)
def label (p : Q.Draw) (j : Hesse) := sec (vertices Q p j)
def depthOf := Q.d+10+n+4
def board := (opSet omegaK (depthOf Q n)).filter isSection
def triangle (p : Q.Draw) (t : TripleIndex) (i : T.Active) :=
  seen {label Q p t.val.1,label Q p t.val.2.1,label Q p t.val.2.2} (T.colors i)
def ordered (p : Q.Draw) (t : TripleIndex) (i : T.Active) :=
  OnTriple (T.colors i) (vertices Q p) t
def positive (p : Q.Draw) (t : TripleIndex) (i : T.Active) :=
  SideCert (board Q n) (T.colors i) (label Q p t.val.1)
    (label Q p t.val.2.1) (label Q p t.val.2.2)

theorem member (p : Q.Draw) (j : Hesse) : label Q p j ∈ board Q n := by
  apply Finset.mem_filter.mpr
  exact ⟨opSet_mono _ (show Q.d+5+2 ≤ Q.d+10+n+4 by omega)
    (Q.global_short p j).sec_mem,⟨_,_,rfl⟩⟩

theorem choose {T : Table Ground} (core : Core T) (p : Q.Draw) (i : T.Active)
    (hw : 0 < T.wt i) (odd : Q.odd T p i) : ∃ t, ordered Q T p t i := by
  obtain ⟨v⟩ := Q.inhabited
  have hm := liftMatrix_retained Q.same Q.red (m := fun u => (p u).val) (p v).property
  exact select_ops core.law T.wt_nn Q.root_cube Q.root_ne hm Q.enough14 Q.root_mem
    (liftMatrix_small Q.global_small (fun u => (p u).val)) i hw odd

theorem exit_iff (p : Q.Draw) (t : TripleIndex) (i : T.Active) :
    Exit (board Q n) (T.colors i) (label Q p t.val.2.1) (label Q p t.val.2.2) ↔
    ¬ Q.confined T n p t i := by
  constructor
  · rintro ⟨r,mem,c,off⟩ s
    obtain ⟨hr,linear⟩ := Finset.mem_filter.mp mem
    exact off (s r hr linear c)
  intro no
  by_contra e
  apply no
  intro r hr hr' color
  by_contra out
  exact e ⟨r,Finset.mem_filter.mpr ⟨hr,hr'⟩,color,out⟩

theorem tricolor_transposed (p : Q.Draw) (t : TripleIndex) (i : T.Active)
    (q : triangle Q T p t i) : triangle Q T p (transposed t) i := by
  change seen {label Q p t.val.2.1,label Q p t.val.1,label Q p t.val.2.2} _
  rw [Finset.insert_comm]
  exact q

private theorem rotate_seen {k : Type*} {a b c : k} {χ : k → Fin 4}
    (hit : seen {a,b,c} χ) : seen {c,a,b} χ := by
  rw [show ({c,a,b} : Finset k) = {a,b,c} by ext; simp; tauto]
  exact hit

theorem tricolor_rotated (p : Q.Draw) (t : TripleIndex) (i : T.Active)
    (q : triangle Q T p t i) : triangle Q T p (rotated t) i :=
  rotate_seen (a := label Q p t.val.1) (b := label Q p t.val.2.1)
    (c := label Q p t.val.2.2) (χ := T.colors i) q

theorem positive_of_no_support (p : Q.Draw) (t : TripleIndex) (i : T.Active)
    (q : triangle Q T p t i) (no : ∀ s, triangle Q T p s i → ¬ Q.confined T n p s i) :
    positive Q T n p t i :=
  ⟨member Q n p _,member Q n p _,member Q n p _,q,
    (exit_iff Q T n p (rotated t) i).mpr (no _ (tricolor_rotated Q T p t i q)),
    (exit_iff Q T n p (transposed t) i).mpr (no _ (tricolor_transposed Q T p t i q)),
    (exit_iff Q T n p t i).mpr (no _ q)⟩

theorem alternative {T : Table Ground} (core : Core T) (p : Q.Draw) (i : T.Active)
    (hw : 0 < T.wt i) (odd : Q.odd T p i) :
    (∃ t, triangle Q T p t i ∧ Q.confined T n p t i) ∨
    (∃ t, ordered Q T p t i ∧ positive Q T n p t i) := by
  by_cases sup : ∃ t, triangle Q T p t i ∧ Q.confined T n p t i
  · exact Or.inl sup
  obtain ⟨t,ord⟩ := choose Q core p i hw odd
  exact Or.inr ⟨t,ord,positive_of_no_support Q T n p t i ord.2.1
    (fun s h hc => sup ⟨s,h,hc⟩)⟩

#print axioms choose
#print axioms exit_iff
#print axioms positive_of_no_support
#print axioms alternative
end ConcreteF.BranchGeometry
