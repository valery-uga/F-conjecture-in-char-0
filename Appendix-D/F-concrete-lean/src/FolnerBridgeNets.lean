import FolnerBridge
import ChartNetJoint

/-!
# Turning local color control into the two physical net comparisons

The first estimate only concerns a displacement of X. The second is for
one displacement per previously listed point, charged on rows naming it
as one of their nine representatives. No comparison with a net point is
assumed without deriving the corresponding displacement bound.
-/
open NumberField
open scoped Classical NumberField
open RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
noncomputable section
namespace ConcreteF.Physical

variable {k V : Type*} [Field k] [NumberField k] [Fintype V]
    {T : Table k} {w : k} {n d : ℕ}
    {P : V → PrimeOf k} {m l s : V → ℕ}
    {E M : V → T.Active → Prop} {B : Finset (Pt k)}

/-- A per-place uniform shift of the third anchor. -/
def BaseMovement (T : Table k) (w : k) (d : ℕ)
    (E : V → T.Active → Prop) (P : V → PrimeOf k) (m : V → ℕ) : Prop :=
  ∀ r : V → Pt k,
    (∀ v, Bdd w d (r v)) →
    (∀ v, boundedPt (P v) (r v)) →
    (∀ v, closePt (P v) (m v) (r v) (1,0)) →
    (∑ v, mass T.wt (fun i => E v i ∧ T.colors i (sec (r v)) ≠ T.colors i RatFunc.X)) ≤
      allowance

/-- A row-dependent representative of an old certificate. The chosen
displacements themselves are uniform over the rows in a given part. -/
def PlaneMovement (T : Table k) (w : k) (d : ℕ)
    (M : V → T.Active → Prop) (P : V → PrimeOf k) (s : V → ℕ)
    (B : Finset (Pt k)) : Prop :=
  ∀ r : V → Pt k → Pt k,
    (∀ v p, p ∈ B → Bdd w d (r v p)) →
    (∀ v p, p ∈ B → closePt (P v) (s v) (r v p) p) →
    (∑ v, mass T.wt (fun i => M v i ∧ Cert (B.image sec) (T.colors i) ∧
      ∃ j, ∃ p ∈ B, sec p = chooseRep (B.image sec) (T.colors i) j ∧
        T.colors i (sec (r v p)) ≠ T.colors i (sec p))) ≤ allowance

variable [∀ v, NeZero (m v)] [∀ v, NeZero (l v)]
    {D : NetLifts P m} {A : NetLifts P l}

def baseList (D : NetLifts P m) (j : DSlots P m) := dNet (D j.1) j.2

variable {x y z : Pt k} {h : Good x y z}

/-- At the first net choose only representatives in the precomputed
slot list. At the second use one motion for the entire earlier list. -/
def net_data (rdy : NetReady A w n) (depth : n+9 ≤ d)
    (mov₁ : BaseMovement T w d E P m) (mov₂ : PlaneMovement T w d M P s B)
    (f : ∀ v, DIndex (R (P v) (m v))) (g : ∀ v, AIndex (R (P v) (l v)))
    (hf : ∀ v, BaseApprox h (D v) w n (f v))
    (hg : ∀ v, PlaneApprox h (A v) w n (s v) B (g v)) :
    TransferData T w h (B.image sec) (aUnion A B) E M (baseList D) where
  baseIndex v := ⟨v,f v⟩
  baseColor := by
    let r := fun v => dPoint h (dData (D v) (f v))
    have u := mov₁ r (fun v => (hf v).short.mono depth)
      (fun v => (hf v).bound) (fun v => (hf v).close)
    simpa only [r,dPoint_eq,baseList] using u
  depth := n+2
  plane v := aNet (A v) (g v)
  bound v := aSlot_small rdy ⟨v,g v⟩
  goes v p hp := aUnion_contains A B ⟨v,g v⟩ (Finset.mem_image_of_mem _ hp)
  planeColor := by
    let r := fun v => aPoint h (aData (A v) (g v))
    have u := mov₂ r (fun v p hp => ((hg v).short p hp).mono (by omega))
      (fun v p hp => (hg v).close p hp)
    refine le_trans (Finset.sum_le_sum fun v _ => mass_mono T.wt_nn ?_) u
    rintro i ⟨mid,cert,j,miss⟩
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp (cert.chosen.mem j)
    refine ⟨mid,cert,j,p,hp,eq,?_⟩
    unfold r
    rw [aPoint_eq,eq]
    exact miss

/-- The net approximation theorems deliver usable comparison data, not
just an abstract finite cover of the coefficient plane. -/
theorem data_of_nets (rdy : NetReady A w n) (depth : n+9 ≤ d)
    (mov₁ : BaseMovement T w d E P m) (mov₂ : PlaneMovement T w d M P s B)
    (first : ∃ f : ∀ v, DIndex (R (P v) (m v)), ∀ v, BaseApprox h (D v) w n (f v))
    (second : ∃ g : ∀ v, AIndex (R (P v) (l v)),
      ∀ v, PlaneApprox h (A v) w n (s v) B (g v)) :
    Nonempty (TransferData T w h (B.image sec) (aUnion A B) E M (baseList D)) := by
  obtain ⟨f,hf⟩ := first
  obtain ⟨g,hg⟩ := second
  exact ⟨net_data rdy depth mov₁ mov₂ f g hf hg⟩

#print axioms net_data
#print axioms data_of_nets
end ConcreteF.Physical
