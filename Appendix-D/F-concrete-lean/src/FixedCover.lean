import FixedMerge

/-!
# The prescribed-line witness on one finite configuration

Four tricolored triangles suffice. The remaining triangle indices
may be filled in arbitrarily when making a common request for a
whole list of configurations.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.Pencil ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (Near UnitVector)
open ConcreteF.SecondChart (Bdd Pick)
noncomputable section
namespace ConcreteF.FixedPencil
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def index (i : ChoiceIndex) : Pick := (i.1.castSucc,i.2.castSucc,i.2.castSucc)
def points (r : Nine) (c : Fin 3) (j : Fin 2) := r (c,j.castSucc)

def formed (T : Table Ground) (L : Pt Ground) (r : Nine) (i : T.Active) :=
  Four L (points r 1) (points r 2) ∧ points r 0 0 ≠ points r 0 1 ∧
    ∀ j : ChoiceIndex, rowEvent T (X r (index j)) (Y r (index j)) (Z r (index j)) i

variable {T : Table Ground} {L : Pt Ground} {r : Nine} {f : ∀ i, SetOf r i → T.Point → ℝ}
variable {u A x d : ℕ} {α η τ : ℝ}

theorem combine {j : T.Active} (h : formed T L r j)
    (hit : ∀ i, ∃ s, τ ≤ f (index i) s (row T T.core j)) :
    accepts T L r (extend (T:=T) r f) τ j := by
  choose s hgood using hit
  let key := fun i => (index i,(s i).val)
  have hi (i) : τ ≤ extend (T:=T) r f (key i) (row T T.core j) := by
    dsimp only [key]
    rw [extend_hit]
    exact hgood i
  rcases alternative h.1 h.2.1 (fun i => line (s i)) (fun i => incident _) with a|b
  · obtain ⟨i,h⟩ := a
    exact .inl ⟨key i,h,hi i⟩
  obtain ⟨i,j,l,ne⟩ := b
  exact .inr ⟨(key i,key j,key l),ne,hi i,hi j,hi l⟩

theorem sides (pos : 0 < η)
    (ready : ∀ i, Ready T (X r i) (Y r i) (Z r i) x d α η)
    (L : Pt Ground) :
    ∃ f : Occ → T.Point → ℝ, (∀ j, UnitVector T (f j)) ∧
      (∀ j, Near T (f j) (rowOp (edge r j).2 (edge r j).1) (sites x) (width x) d η) ∧
      mass T.wt (fun j => formed T L r j ∧ ¬accepts T L r f ((α^3/2^16)/4) j) ≤ 27*α := by
  choose f miss spec using ready
  have both := extend_near (r:=r) (T:=T) (f:=f) pos spec
  refine ⟨extend (T := T) r f,fun i => (both i).1,fun i => (both i).2,?_⟩
  let P := fun i j => rowEvent T (X r i) (Y r i) (Z r i) j ∧
    ∀ s, f i s (row T T.core j) < (α^3/2^16)/4
  refine le_trans (mass_mono T.wt_nn ?_) ((mass_exists_le _ T.wt_nn P).trans ?_)
  · rintro j ⟨v,none⟩
    by_contra absent
    apply none
    apply combine v
    intro i
    by_contra! lo
    exact absent ⟨index i,v.2.2 i,lo⟩
  refine (Finset.sum_le_sum (fun i _ => (miss i).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,SecondChart.pick_count,nsmul_eq_mul]
  norm_num

theorem one (h : Range u A α η) (hr : ∀ i, Bdd omegaK u (r i))
    (short : Bdd omegaK (u+4) L) (ac : A ≤ x) (dd : u+4+5 ≤ d)
    (ready : ∀ i, Ready T (X r i) (Y r i) (Z r i) x (pencilCost α η d)
      (portion α) (drift α η)) :
    ∃ g : T.Point → ℝ, UnitVector T g ∧
      Near T g (rowOp L.2 L.1) (sites x) (pencilWidth u x α η) d η ∧
      mass T.wt (fun i => formed T L r i ∧ g (row T T.core i) < outcome α/2) ≤ α := by
  obtain ⟨f,unit,near,bad⟩ := sides (initial_pos h.valid) ready L
  have large := h.big.trans ac
  have live : (sites x).Nonempty := Finset.nonempty_coe_sort.mp (sites_nonempty x)
  have wpos := TriEnergy.Residual.FixedField.width_pos large
  have wunit := (width_small large).le.trans (by norm_num : (1:ℝ)/10 ≤ 1)
  obtain ⟨w,uw,jw,miss⟩ := merge_at h.valid live wpos wunit h.degree dd hr short unit near
  refine ⟨w,uw,jw,le_trans (mass_mono T.wt_nn ?_)
    ((mass_or T.wt_nn bad miss).trans_eq (exact_charge α))⟩
  rintro i ⟨pi,low⟩
  by_cases a : accepts T L r f (firstLevel α) i
  · exact .inr ⟨a,low⟩
  exact .inl ⟨pi,a⟩

#print axioms one
end ConcreteF.FixedPencil
