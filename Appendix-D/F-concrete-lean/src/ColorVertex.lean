import ColorTriple

/-! An active point occurs in an ordered triangle from the same plane. -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.SecondChart
open ConcreteF.LinearChild
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {p : ℕ} {B : Finset (Pt Ground)} {χ : RatFunc Ground → Fin 4}
    {S : Finset (RatFunc Ground)} {x y z : Pt Ground}

def vertex (j : Menu p) (x : Pt Ground) :=
  x = j.1.val ∨ x = j.2.1.val ∨ x = j.2.2.val

theorem choose_vertex (core : Core T) (room : p+9 ≤ actionDepth) (u : T.Active)
    (pos : 0 < T.wt u) (cert : Cert (plane p) (T.colors u)) (hx : x ∈ points p)
    (nz : T.colors u (sec x) ≠ 0) : ∃ j : Menu p, active T j u ∧ vertex j x := by
  obtain ⟨a,b,c,h,g,mem⟩ := through cert ((plane_depth p).trans (opSet_mono _ (by omega)))
    (core.law.lines T.wt_nn u pos) hx nz
  let A : ↥(points p) := ⟨a,h.mx⟩
  let B : ↥(points p) := ⟨b,h.my⟩
  let C : ↥(points p) := ⟨c,h.mz⟩
  rcases pick_ops g (core.law.quartets T.wt_nn u pos) (opSet_mono _ room)
    (short A le_rfl) (short B le_rfl) (short C le_rfl) h.seen with o|o|o
  · exact ⟨(A,B,C),⟨cert,o⟩,mem⟩
  · exact ⟨(B,A,C),⟨cert,o⟩,by change x = b ∨ x = a ∨ x = c; tauto⟩
  exact ⟨(C,B,A),⟨cert,o⟩,by change x = c ∨ x = b ∨ x = a; tauto⟩

def changes (T : Table Ground) (b : Pt Ground → Pt Ground) (u : T.Active) (x : Pt Ground) :=
  T.colors u (sec (b x)) ≠ T.colors u (sec x)

def lost (T : Table Ground) (A : T.Active → Prop) (j : Menu p)
    (b : Pt Ground → Pt Ground) (u : T.Active) :=
  A u ∧ active T j u ∧ ∃ x, vertex j x ∧ changes T b u x

theorem union (core : Core T) (room : p+9 ≤ actionDepth) {A : T.Active → Prop}
    (reg : ∀ u, A u → Cert (plane p) (T.colors u)) (b : Pt Ground → Pt Ground) :
    mass T.wt (fun u => A u ∧ ∃ x ∈ points p, T.colors u (sec x) ≠ 0 ∧ changes T b u x) ≤
      ∑ j : Menu p, mass T.wt (lost T A j b) := by
  refine (Pencil.mass_pos T.wt_nn ?_).trans (mass_exists_le _ T.wt_nn (fun j : Menu p => lost T A j b))
  rintro u pos ⟨hu,x,hx,nz,ne⟩
  obtain ⟨j,a,v⟩ := choose_vertex core room u pos (reg u hu) hx nz
  exact ⟨j,hu,a,x,v,ne⟩

#print axioms union
end ConcreteF.Windows.Colors
