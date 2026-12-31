import PencilMerge

/-!
# Choosing three covered, nonconcurrent lines on a regular certificate

All 27 triples are fixed by the nine representatives. Their indices
are independent of the weights and of any subsequent place assignment.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Signed (Places)
open ConcreteF.SecondChart (Pick NineReps Bdd det FromList fromNine sec)
open ConcreteF.JointWindow (Near UnitVector)
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

abbrev Nine := NineReps Ground
def X (r : Nine) (i : Pick) := r (0,i.1)
def Y (r : Nine) (i : Pick) := r (1,i.2.1)
def Z (r : Nine) (i : Pick) := r (2,i.2.2)
abbrev SetOf (r : Nine) (i : Pick) := Side (X r i) (Y r i) (Z r i)
def edge (r : Nine) (j : Occ) := (threeC (X r j.1) (Y r j.1) (Z r j.1) j.2,
  threeM (X r j.1) (Y r j.1) (Z r j.1) j.2)

def present (T : Table Ground) (r : Nine) (i : T.Active) :=
  FromList (fromNine r) (T.colors i) r

variable {T : Table Ground} {r : Nine} {S : Places} {u d n : ℕ} {v α η : ℝ}

theorem edge_bound (hr : ∀ i, Bdd omegaK u (r i)) (j : Occ) :
    Bdd omegaK (u+4) (edge r j) := by
  have l := Tree.threeLine_mem (hr (0,j.1.1)) (hr (1,j.1.2.1)) (hr (2,j.1.2.2)) j.2
  exact ⟨l.2.1,l.1⟩

theorem entries (hr : ∀ i, Bdd omegaK u (r i)) (dn : u+2 ≤ n) :
    (fromNine r).image sec ⊆ opSet omegaK n := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact opSet_mono _ dn (hr i).sec_mem

theorem colors {j : T.Active} (h : present T r j) (i : Pick) :
    rowEvent T (X r i) (Y r i) (Z r i) j := by
  obtain ⟨_,_,_,cx,cy,cz⟩ := h.pick i
  unfold rowEvent X Y Z
  rw [cx,cy,cz]
  decide

def extend (r : Nine) (f : ∀ i, SetOf r i → T.Point → ℝ) (j : Occ) : T.Point → ℝ :=
  if h : ∃ s : SetOf r j.1, s.val = j.2 then f j.1 (Classical.choose h) else 0

theorem extend_hit {f : ∀ i, SetOf r i → T.Point → ℝ} {i : Pick} (s : SetOf r i) :
    extend (T := T) r f (i,s.val) = f i s := by
  have h : ∃ t : SetOf r i, t.val = s.val := ⟨s,rfl⟩
  simp only [extend,dif_pos h]
  exact congrArg (f i) (Subtype.ext (Classical.choose_spec h))

theorem extend_near {f : ∀ i, SetOf r i → T.Point → ℝ} (pos : 0 < η)
    (spec : ∀ i s, UnitVector T (f i s) ∧
      Near T (f i s) (rowOp (line s).2 (line s).1) S v d η) (j : Occ) :
    UnitVector T (extend (T := T) r f j) ∧
    Near T (extend (T := T) r f j) (rowOp (edge r j).2 (edge r j).1) S v d η := by
  unfold extend
  split
  · rename_i h
    have eq : edge r j = line (Classical.choose h) := by
      simp only [edge,line,Classical.choose_spec h]
    rw [eq]
    exact spec _ _
  refine ⟨unit_zero _,fun _ _ => ?_⟩
  rw [shift_zero,sub_zero,rootNorm_zero]
  exact pos.le

theorem spread {f : ∀ i, SetOf r i → T.Point → ℝ} {τ : ℝ}
    (named : (fromNine r).image sec ⊆ opSet omegaK n) (test : T.tests omegaK n)
    (j : T.Active) (pos : 0 < T.wt j) (h : present T r j)
    (hit : ∀ i, ∃ s, τ ≤ f i s (row T T.core j)) :
    ∃ q, holds T (edge r) (extend (T := T) r f) τ q j := by
  choose s e using hit
  have joint := h.three named ((T.law test).lines T.wt_nn j pos) (fun i => line (s i))
    (fun i => incident _)
  obtain ⟨a,b,c,ne⟩ := joint
  have v (i : Pick) : τ ≤ extend (T := T) r f (i,(s i).val) (row T T.core j) := by
    rw [extend_hit]
    exact e i
  exact ⟨((a,(s a).val),(b,(s b).val),(c,(s c).val)),ne,v a,v b,v c⟩

theorem mass_pos {I : Type*} [Fintype I] {μ : I → ℝ} (nn : ∀ i, 0 ≤ μ i)
    {E F : I → Prop} (h : ∀ i, 0 < μ i → E i → F i) : mass μ E ≤ mass μ F := by
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (nn i).eq_or_lt with z|p
  · simp only [←z,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (flag_mono (h i p)) p.le

theorem occurrences (hr : ∀ i, Bdd omegaK u (r i)) (dn : u+2 ≤ n) (test : T.tests omegaK n)
    {x : ℕ} (pos : 0 < η)
    (ready : ∀ i, Ready T (X r i) (Y r i) (Z r i) x d α η) :
    ∃ f : Occ → T.Point → ℝ, (∀ j, UnitVector T (f j)) ∧
      (∀ j, Near T (f j) (rowOp (edge r j).2 (edge r j).1)
        (TriEnergy.Residual.FixedField.sites x) (TriEnergy.Residual.FixedField.width x) d η) ∧
      mass T.wt (fun j => present T r j ∧
        ¬∃ q, holds T (edge r) f ((α^3/2^16)/4) q j) ≤ 27*α := by
  choose f miss spec using ready
  have both := extend_near (r:=r) (T:=T) (f:=f) pos spec
  refine ⟨extend (T := T) r f,fun i => (both i).1,fun i => (both i).2,?_⟩
  let P := fun i j => rowEvent T (X r i) (Y r i) (Z r i) j ∧
    ∀ s, f i s (row T T.core j) < (α^3/2^16)/4
  refine le_trans (mass_pos T.wt_nn ?_) ((mass_exists_le _ T.wt_nn P).trans ?_)
  · rintro j pj ⟨h,no⟩
    by_contra absent
    apply no
    refine spread (entries hr dn) test _ pj h ?_
    intro i
    by_contra! off
    exact absent ⟨i,colors h i,off⟩
  refine (Finset.sum_le_sum (fun i _ => (miss i).le)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,SecondChart.pick_count,nsmul_eq_mul]
  norm_num

#print axioms entries
#print axioms spread
#print axioms occurrences
end ConcreteF.Pencil
