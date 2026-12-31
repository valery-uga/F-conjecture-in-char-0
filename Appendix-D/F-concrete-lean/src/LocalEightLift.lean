import LocalEightOps
import FRBase

/-!
# Lifting the elementary tests to a coefficient ring

We need no field structure on the quotient. The embeddings, reductions
and representatives are explicit data. The two coordinates of a point
are the slope and intercept, in this order.
-/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.Final

/-- Representatives in a coefficient ring O with values in k, and a
reduction to a ring R. The section need not respect the ring operations. -/
structure QuotientLift (O k R : Type*) [CommRing O] [Field k] [CommRing R] where
  emb : O →+* k
  inj : Function.Injective emb
  red : O →+* R
  lift : R → O
  sec : ∀ r, red (lift r) = r

namespace QuotientLift
variable {O k R : Type*} [CommRing O] [Field k] [CommRing R] (L : QuotientLift O k R)

def up (x : Pt R) : Pt O := (L.lift x.1, L.lift x.2)
def down (x : Pt O) : Pt R := (L.red x.1, L.red x.2)
def read (x : Pt O) : RatFunc k := lin (L.emb x.1) (L.emb x.2)
def label (x : Pt R) : RatFunc k := L.read (L.up x)

@[simp] theorem down_up (x : Pt R) : L.down (L.up x) = x := by
  simp [up,down,L.sec]

theorem down_add (x y : Pt O) : L.down (x+y) = L.down x + L.down y := by
  ext <;> simp [down]

theorem down_mul (x : Pt O) (s : O) : L.down (s • x) = L.red s • L.down x := by
  ext <;> simp [down]

theorem read_add (x y : Pt O) : L.read (x+y) = L.read x + L.read y := by
  simp [read,lin]
  ring

theorem read_mul (x : Pt O) (s : O) :
    L.read (s • x) = RatFunc.C (L.emb s) * L.read x := by
  simp [read,lin]
  ring

theorem read_line (x y : Pt O) (s : O) :
    L.read (linePt x y s) = L.read x + RatFunc.C (L.emb s) * L.read y :=
  (L.read_add _ _).trans (congrArg ((L.read x) + ·) (L.read_mul _ _))

theorem down_line (x y : Pt O) (s : O) :
    L.down (linePt x y s) = linePt (L.down x) (L.down y) (L.red s) :=
  (L.down_add _ _).trans (congrArg ((L.down x) + ·) (L.down_mul _ _))

theorem read_section (x : Pt O) : isSection (L.read x) := ⟨_,_,rfl⟩

private theorem lin_zero {a b : k} (h : lin a b = 0) : a = 0 ∧ b = 0 := by
  by_cases h0 : a = 0
  · subst a
    simpa [lin] using h
  have ha : RatFunc.C a ≠ 0 := (map_ne_zero _).mpr h0
  exfalso
  apply variable_varies (k := k)
  refine ⟨-b/a,?_⟩
  rw [map_div₀,map_neg,eq_div_iff ha,mul_comm]
  exact eq_neg_of_add_eq_zero_left h

theorem read_injective : Function.Injective L.read := by
  intro x y h
  have hz : lin (L.emb (x.1-y.1)) (L.emb (x.2-y.2)) = 0 := by
    simp only [read,lin,map_sub] at h ⊢
    linear_combination h
  have h0 := lin_zero hz
  exact Prod.ext (sub_eq_zero.mp (L.inj (h0.1.trans (map_zero L.emb).symm)))
    (sub_eq_zero.mp (L.inj (h0.2.trans (map_zero L.emb).symm)))

theorem read_independent {u v : Pt O} (hn : det2 u v ≠ 0) :
    independent (L.read u) (L.read v) := by
  constructor
  · intro he
    have h0 := L.read_injective (he.trans (show (0 : RatFunc k) = L.read 0 by simp [read,lin]))
    simp [det2,h0] at hn
  intro c hc
  have hz : lin (L.emb v.1 - c*L.emb u.1) (L.emb v.2 - c*L.emb u.2) = 0 := by
    simp only [read,lin,map_sub,map_mul] at hc ⊢
    linear_combination hc
  have h0 := lin_zero hz
  apply hn
  apply L.inj
  rw [det2,map_sub,map_mul,map_mul,map_zero,sub_eq_zero.mp h0.1,sub_eq_zero.mp h0.2]
  ring

theorem read_basis [Nontrivial R] {u v : Pt R} (hb : basis u v) :
    independent (L.label u) (L.label v) := by
  apply L.read_independent
  intro h
  apply hb.ne_zero
  have q := congrArg L.red h
  simpa only [up,det2,map_sub,map_zero,map_mul,L.sec] using q

/-- Both scalar coordinates can be formed at depth d. -/
def Small (w : k) (d : ℕ) (x : Pt O) : Prop :=
  RatFunc.C (L.emb x.1) ∈ opSet w d ∧ RatFunc.C (L.emb x.2) ∈ opSet w d

def SmallLifts (w : k) (d : ℕ) : Prop :=
  ∀ t : R, RatFunc.C (L.emb (L.lift t)) ∈ opSet w d

variable {L} {w : k} {d d' : ℕ} {x y : Pt O}

theorem SmallLifts.up (h : L.SmallLifts w d) (x : Pt R) : L.Small w d (L.up x) :=
  ⟨h x.1, h x.2⟩

theorem Small.mono (h : L.Small w d x) (le : d ≤ d') : L.Small w d' x :=
  ⟨opSet_mono w le h.1,opSet_mono w le h.2⟩

theorem Small.add (h : L.Small w d x) (g : L.Small w d y) :
    L.Small w (d+1) (x+y) := by
  simp only [Small,Prod.fst_add,Prod.snd_add,map_add]
  exact ⟨opSet_add h.1 g.1,opSet_add h.2 g.2⟩

theorem Small.mul (h : L.Small w d x) {s : O} (g : RatFunc.C (L.emb s) ∈ opSet w d) :
    L.Small w (d+1) (s • x) := by
  simp only [Small,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul]
  exact ⟨opSet_mul g h.1,opSet_mul g h.2⟩

theorem Small.line (h : L.Small w d x) (q : L.Small w d y) {s : O}
    (g : RatFunc.C (L.emb s) ∈ opSet w d) :
    L.Small w (d+2) (linePt x y s) :=
  (h.mono (Nat.le_succ _)).add (q.mul g)

theorem Small.read (h : L.Small w d x) : L.read x ∈ opSet w (d+2) :=
  opSet_add (opSet_mul h.1 (opSet_X _ _)) (opSet_mono w (Nat.le_succ _) h.2)

theorem SmallLifts.label (h : L.SmallLifts w d) (x : Pt R) : L.label x ∈ opSet w (d+2) :=
  (h.up x).read

end QuotientLift

#print axioms QuotientLift.read_injective
#print axioms QuotientLift.read_basis
#print axioms QuotientLift.SmallLifts.label

end ConcreteF.Final
