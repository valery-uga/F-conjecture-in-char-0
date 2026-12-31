import LocalHesseLift

/-!
# Simultaneous representatives for the Hesse matrices

Lifting the nine entries separately does not require any compatibility
of the chosen representatives with ring operations.
-/
open scoped Classical
noncomputable section
namespace ConcreteF.Final
variable {k O V : Type*} [Field k] [CommRing O]
    {R : V → Type*} [∀ v, CommRing (R v)]
    {G : QuotientLift O k (∀ v, R v)} {L : ∀ v, QuotientLift O k (R v)}

def liftMatrix (G : QuotientLift O k (∀ v, R v)) (m : ∀ v, Mat3 (R v)) : Mat3 O :=
  Matrix.of fun i j => G.lift (fun v => m v i j)

theorem liftMatrix_red (red : ∀ v x, (L v).red x = G.red x v)
    (m : ∀ v, Mat3 (R v)) (v : V) :
    (L v).red.mapMatrix (liftMatrix G m) = m v := by
  ext i j
  change (L v).red (G.lift (fun u => m u i j)) = m v i j
  rw [red,G.sec]

theorem liftMatrix_small {w : k} {d : ℕ} (h : G.SmallLifts w d)
    (m : ∀ v, Mat3 (R v)) (i j : Fin 3) :
    RatFunc.C (G.emb (liftMatrix G m i j)) ∈ opSet w d :=
  h (fun v => m v i j)

variable [∀ v, Nontrivial (R v)]

theorem liftMatrix_retained (same : ∀ v, (L v).emb = G.emb)
    (red : ∀ v x, (L v).red x = G.red x v)
    {m : ∀ v, Mat3 (R v)} {z : O} {v : V} (hm : retained ((L v).red z) (m v)) :
    retained (G.emb z) (G.emb.mapMatrix (liftMatrix G m)) := by
  rw [← same v]
  apply QuotientLift.retained_of_reduction (L := L v)
  rw [liftMatrix_red red m v]
  exact hm

theorem liftMatrix_reduces (same : ∀ v, (L v).emb = G.emb)
    (red : ∀ v x, (L v).red x = G.red x v)
    {m : ∀ v, Mat3 (R v)} {z : O} {v : V} (hm : retained ((L v).red z) (m v))
    (i : RationalSections.Rooted.Hesse) :
    (L v).ReducesPt (drawPt (G.emb z) (G.emb.mapMatrix (liftMatrix G m)) i)
      (drawPt ((L v).red z) (m v) i) := by
  rw [← same v, ← liftMatrix_red red m v]
  exact QuotientLift.reduces_draw (by rw [liftMatrix_red red m v]; exact hm) i

#print axioms liftMatrix_red
#print axioms liftMatrix_retained
#print axioms liftMatrix_reduces
end ConcreteF.Final
