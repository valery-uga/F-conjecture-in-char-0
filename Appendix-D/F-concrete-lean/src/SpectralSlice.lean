import SpectralPositive

/-!
# Decomposition indexed by the subsets of a finite set

The place set may shrink when one factor is removed. For that reason
the partition of unity is first proved on an arbitrary finite subset.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {G A S : Type*} [CommGroup G] [Fintype A]
    (q : S → A → ℝ) (x : S → A → G)

def piece (V L : Finset S) : Op G :=
  (∏ v ∈ L, (1-R (q v) (x v))) * ∏ v ∈ V \ L, R (q v) (x v)

theorem piece_total (V : Finset S) :
    ∑ L ∈ V.powerset, piece q x V L = 1 := by
  unfold piece
  rw [← Finset.prod_add]
  simp

theorem piece_erase (V L : Finset S) (v : S) (mem : v ∈ V) (out : v ∉ L) :
    piece q x V L = R (q v) (x v) * piece q x (V.erase v) L := by
  have e : V.erase v \ L = (V \ L).erase v := by ext i; simp [and_assoc]
  have p := Finset.prod_erase_mul (V \ L) (fun j => R (q j) (x j))
    (Finset.mem_sdiff.mpr ⟨mem,out⟩)
  rw [piece,piece,e,← p]
  ring

def groupAt (v₀ : S) (C : S → Bool) (L : Finset S) : Prop :=
  (L = ∅ ∧ C v₀ = true) ∨ ∃ v, L = {v} ∧ C v = true

def partialCut (V : Finset S) (v₀ : S) (C : S → Bool) : Op G :=
  ∑ L ∈ V.powerset, if groupAt v₀ C L then piece q x V L else 0

theorem group_out {v₀ : S} {C : S → Bool} {L : Finset S} {v : S}
    (h : groupAt v₀ C L) (hv : C v = false) : v ∉ L := by
  rcases h with ⟨rfl,_⟩|⟨j,rfl,p⟩
  · exact Finset.notMem_empty _
  intro a
  have u := Finset.mem_singleton.mp a
  exact Bool.false_ne_true (hv.symm.trans ((congrArg C u).trans p))

theorem partial_factor (V : Finset S) (v₀ : S) (C : S → Bool)
    (v : S) (mem : v ∈ V) (hv : C v = false) :
    partialCut q x V v₀ C = R (q v) (x v) * partialCut q x (V.erase v) v₀ C := by
  unfold partialCut
  rw [Finset.mul_sum]
  have hsel (L : Finset S) (hl : L ∈ V.powerset) (p : groupAt v₀ C L) :
      L ∈ (V.erase v).powerset := by
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun h => group_out p hv (h ▸ hi),Finset.mem_powerset.mp hl hi⟩
  have hsub : (V.erase v).powerset ⊆ V.powerset :=
    Finset.powerset_mono.mpr (Finset.erase_subset _ _)
  rw [← Finset.sum_subset hsub (f := fun L =>
    if groupAt v₀ C L then piece q x V L else 0)
    (fun L hl hn => if_neg (fun p => hn (hsel L hl p)))]
  apply Finset.sum_congr rfl
  intro L _
  by_cases p : groupAt v₀ C L
  · rw [if_pos p,if_pos p,piece_erase q x _ _ v mem (group_out p hv)]
  rw [if_neg p,if_neg p,mul_zero]

theorem group_disjoint {J : Type*} (v₀ : S) (C : J → S → Bool)
    (hd : ∀ i j v, C i v = true → C j v = true → i = j)
    (L : Finset S) {i j : J} (i0 : groupAt v₀ (C i) L) (j0 : groupAt v₀ (C j) L) :
    i = j := by
  rcases i0 with ⟨rfl,u⟩|⟨v,rfl,u⟩
  · rcases j0 with ⟨_,t⟩|⟨v,e,_⟩
    · exact hd _ _ _ u t
    simp at e
  rcases j0 with ⟨e,_⟩|⟨v',e,t⟩
  · simp at e
  have d : v = v' := by simpa using e
  exact hd _ _ v u (d.symm ▸ t)

variable [Fintype S]

theorem W_eq (L : Finset S) : W q x L = piece q x Finset.univ L := rfl

theorem W_total : ∑ L : Finset S, W q x L = 1 := by
  simpa only [Finset.powerset_univ,W_eq] using piece_total q x Finset.univ

theorem sum_group (v₀ : S) (C : S → Bool) (F : Finset S → Op G) :
    (∑ L : Finset S, if groupAt v₀ C L then F L else 0) =
      (∑ v : S, if C v then F {v} + if v = v₀ then F ∅ else 0 else 0) := by
  have point (L : Finset S) :
      (if groupAt v₀ C L then F L else 0) =
        (if L = ∅ then (if C v₀ then F L else 0) else 0) +
        ∑ v : S, if L = {v} then (if C v then F L else 0) else 0 := by
    by_cases h : L = ∅
    · subst L
      simp [groupAt]
    by_cases s : ∃ v : S, L = {v}
    · obtain ⟨v,rfl⟩ := s
      simp [groupAt]
    push Not at s
    simp [groupAt,h,s]
  simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := (Finset.univ : Finset (Finset S)))
    (t := (Finset.univ : Finset S))]
  have sep (v : S) :
      (if C v then F {v} + if v = v₀ then F ∅ else 0 else 0) =
      (if v = v₀ then (if C v₀ then F ∅ else 0) else 0) +
      (if C v then F {v} else 0) := by
    by_cases e : v = v₀
    · subst v
      cases h : C v₀ <;> simp [add_comm]
    simp [e]
  simp_rw [sep,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem Bcut_eq (v₀ : S) (C : S → Bool) :
    Bcut q x v₀ C = partialCut q x Finset.univ v₀ C := by
  rw [partialCut,Finset.powerset_univ,← show W q x = piece q x Finset.univ from rfl,
      sum_group]
  rfl

theorem Bcut_factor (v₀ : S) (C : S → Bool) (v : S) (hv : C v = false) :
    Bcut q x v₀ C = R (q v) (x v) * partialCut q x (Finset.univ.erase v) v₀ C := by
  rw [Bcut_eq,partial_factor q x _ v₀ C v (Finset.mem_univ v) hv]

#print axioms piece_total
#print axioms Bcut_eq
#print axioms Bcut_factor

end ConcreteF.TriEnergy.Spectral
