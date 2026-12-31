import CRTLatticeComplex

/-!
# Arithmetic cells in the product of the actual completions

The finite coordinates now lie in completions. Each one can be replaced
by a field element in the same closed ball, without any change in the
admissible labels. This proves the disjoint partition and equivariance
without selecting sections of the completion maps.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (placeMap completedField local_density
  local_ultrametric norm_placeMap)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Local (v : Place) := completedField (.inr v)
abbrev Locals (P : Finset Place) := (v : ↥P) → Local v.val
abbrev Space (P : Finset Place) := ComplexArch × Locals P

def diagonal (P : Finset Place) (N : ℕ) : Ground →+ Space P where
  toFun x := (archEquiv (map P N x).1, fun v => placeMap (.inr v.val) x)
  map_zero' := by
    apply Prod.ext
    · simp
    · funext v
      exact map_zero _
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext v
      exact map_add _ _ _

theorem diagonal_arch (P : Finset Place) (N : ℕ) (x : Ground) (v : InfinitePlace Ground) :
    (diagonal P N x).1 v = v.embedding x / N := map_arch (P := P) _ _ _

theorem diagonal_finite (P : Finset Place) (N : ℕ) (x : Ground) (v : ↥P) :
    (diagonal P N x).2 v = placeMap (.inr v.val) x := rfl

def FullCell (P : Finset Place) (M N : ℕ) (z : Space P) :=
  (∀ i, 0 ≤ archEquiv.symm z.1 i ∧ archEquiv.symm z.1 i < (M:ℝ)/N) ∧
    ∀ v, ‖z.2 v‖ ≤ valAt v.val M

def FullLabel (P : Finset Place) (M N : ℕ) (z : Space P) (x : Ground) :=
  IntegralAway P x ∧ FullCell P M N (z - diagonal P N x)

variable {P : Finset Place} {M N : ℕ}

theorem local_choice (hm : 0 < M) (z : Locals P) :
    ∃ u : ↥P → Ground, ∀ v : ↥P, dist (z v) (placeMap (.inr v.val) (u v)) ≤ valAt v.val M := by
  have each (v : ↥P) : ∃ a : Ground, dist (z v) (placeMap (.inr v.val) a) ≤ valAt v.val M := by
    obtain ⟨a,ha⟩ := (local_density (.inr v.val)).exists_dist_lt (z v) (pos_nat v.val hm)
    exact ⟨a, ha.le⟩
  exact Classical.axiomOfChoice each

theorem local_match (v : Place) (z : Local v) (u : Ground)
    (hu : dist z (placeMap (.inr v) u) ≤ valAt v M) (x : Ground) :
    ‖z - placeMap (.inr v) x‖ ≤ valAt v M ↔ valAt v (u-x) ≤ valAt v M := by
  let _ := local_ultrametric v
  have eq : valAt v (u-x) = dist (placeMap (.inr v) u) (placeMap (.inr v) x) := by
    rw [dist_eq_norm,← map_sub,norm_placeMap]
  rw [eq,← dist_eq_norm]
  constructor
  · intro h
    exact (dist_triangle_max _ z _).trans (max_le ((dist_comm _ _).trans_le hu) h)
  · intro h
    exact (dist_triangle_max _ (placeMap (.inr v) u) _).trans (max_le hu h)

theorem full_iff (z : Space P) (u : ↥P → Ground)
    (hu : ∀ v : ↥P, dist (z.2 v) (placeMap (.inr v.val) (u v)) ≤ valAt v.val M)
    (x : Ground) :
    FullLabel P M N z x ↔ Label P M N (archEquiv.symm z.1,u) x := by
  apply and_congr_right
  intro _
  refine and_congr ?_ ?_
  · change (∀ i, 0 ≤ archEquiv.symm (z.1 - archEquiv (map P N x).1) i ∧
      archEquiv.symm (z.1 - archEquiv (map P N x).1) i < (M:ℝ)/N) ↔ _
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
    exact Iff.rfl
  · exact forall_congr' (fun v => local_match v.val (z.2 v) (u v) (hu v) x)

theorem full_exists (P : Finset Place) (hm : 0 < M) (hn : 0 < N) (z : Space P) :
    ∃ x, FullLabel P M N z x := by
  obtain ⟨u,hu⟩ := local_choice hm z.2
  obtain ⟨x,hx⟩ := exists_label P hm hn (archEquiv.symm z.1,u)
  exact ⟨x,(full_iff z u hu x).mpr hx⟩

theorem full_unique (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    {z : Space P} {x y : Ground} (hx : FullLabel P M N z x) (hy : FullLabel P M N z y) :
    x = y := by
  obtain ⟨u,hu⟩ := local_choice hm z.2
  exact unique_label P hm hn suit ((full_iff z u hu x).mp hx) ((full_iff z u hu y).mp hy)

theorem full_partition (P : Finset Place) (hm : 0 < M) (hn : 0 < N)
    (suit : Suitable P M) (z : Space P) : ∃! x, FullLabel P M N z x := by
  obtain ⟨x,hx⟩ := full_exists P hm hn z
  exact ⟨x,hx,fun _ hy => full_unique hm hn suit hy hx⟩

def fullRound (P : Finset Place) (hm : 0 < M) (hn : 0 < N) (z : Space P) : Ground :=
  (full_exists P hm hn z).choose

theorem fullRound_spec (hm : 0 < M) (hn : 0 < N) (z : Space P) :
    FullLabel P M N z (fullRound P hm hn z) :=
  (full_exists P hm hn z).choose_spec

theorem fullRound_eq (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (z : Space P) (x : Ground) :
    fullRound P hm hn z = x ↔ FullLabel P M N z x := by
  constructor
  · rintro rfl
    exact fullRound_spec hm hn z
  exact fun hx => full_unique hm hn suit (fullRound_spec hm hn z) hx

theorem fullRound_add (hm : 0 < M) (hn : 0 < N) (suit : Suitable P M)
    (z : Space P) {x : Ground} (hx : IntegralAway P x) :
    fullRound P hm hn (z + diagonal P N x) = fullRound P hm hn z + x := by
  rw [fullRound_eq hm hn suit]
  refine ⟨(fullRound_spec hm hn z).1.add hx,?_⟩
  rw [map_add, add_sub_add_right_eq_sub]
  exact (fullRound_spec hm hn z).2

#print axioms full_partition
#print axioms fullRound_add
end ConcreteF.CRT.Lattice
