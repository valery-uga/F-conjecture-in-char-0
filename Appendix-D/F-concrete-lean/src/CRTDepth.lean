import CRTArithmetic
import CRTControlled
import ChartNetSize

/-!
# Weak approximation fits one E step

At initial size x, allow input labels of depth t ≤ x with t ≥ p.
The residue sizes, inverse precision and forbidden point count can already
be as large as P(x). The resulting witnesses belong to the depth E(x) set.
-/
open scoped Classical NumberField
open NumberField RationalSections ExplicitCurve
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.CRT

variable {t x Q J e : ℕ}

theorem dimWithin (hx : primeP ≤ x) : Within x 1 dimD := by
  have h : 2 ≤ x := primeP_prime.two_le.trans hx
  exact (Within.start h h).mul (Within.start h ((Nat.sub_le primeP 1).trans hx))

theorem scalarWithin (ht : primeP ≤ t) (tx : t ≤ x) : Within x 1 (scalarBound t) :=
  Within.single (primeP_prime.two_le.trans (ht.trans tx))
    ((SecondChart.scalarBound_le_P ht).trans (P.mono tx))

theorem support_count_le_E (ht : primeP ≤ t) (tx : t ≤ x) (cap : Q ≤ P x) :
    (primeList Ground Q).card ≤ E x := by
  have b : 100 ≤ x := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (ht.trans tx))
  refine (primeList_card _ _).trans ?_
  rw [ground_dim]
  have small := Within.single (show 2 ≤ x by omega) cap
  exact (small.factorial.pow (dimWithin (ht.trans tx))).pay ((by decide : 4 ≤ 100).trans b)

theorem uniformDepth_le_E (ht : primeP ≤ t) (tx : t ≤ x) (cap : Q ≤ P x)
    (j : J ≤ P x) (ep : e ≤ P x) : uniformDepth t Q J e ≤ E x := by
  have b : 100 ≤ x := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (ht.trans tx))
  have base : 2 ≤ x := (by decide : 2 ≤ 100).trans b
  have one := Within.start base ((by decide : 1 ≤ 100).trans b)
  have two := Within.start base base
  have three := Within.start base ((by decide : 3 ≤ 100).trans b)
  have four := Within.start base ((by decide : 4 ≤ 100).trans b)
  have d := dimWithin (ht.trans tx)
  have n := three.mul (Within.start base (ht.trans tx))
  have a := two.mul n
  have M := scalarWithin ht tx
  have H := M.factorial
  have Jw := Within.single base j
  have Ew := Within.single base ep
  have Qw := Within.single base cap
  have m := ((H.pow d).mul Ew).add one
  have N := (Qw.factorial.pow d).pow m
  have D := H.mul (one.add (N.mul ((a.add Jw).mul Ew)))
  have l := (N.add a).add one
  have r := (((d.mul (two.mul (D.mul M))).add one).add a).add two
  have final := ((((l.add r).add N).add D).add Jw).add four
  exact final.pay (Nat.le_trans (by decide) b)

/-- Any prescribed short targets, at all selected places simultaneously. -/
theorem weak_step (ht : primeP ≤ t) (tx : t ≤ x)
    (he : 0 < e) (ep : e ≤ P x)
    (S : Finset (AllPlaces Ground))
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ P x)
    (u : AllPlaces Ground → Ground) (small : ∀ v ∈ S, RatFunc.C (u v) ∈ opSet omegaK t)
    (F : Finset Ground) (budget : F.card ≤ P x) :
    ∃ y : Ground, y ∉ F ∧ RatFunc.C y ∈ opSet omegaK (E x) ∧
      ∀ v ∈ S, placeNorm v (y-u v) < (e:ℝ)⁻¹ := by
  obtain ⟨y,hy,bd,hit⟩ := controlled_places ht he S cap u small F budget
  exact ⟨y,hy,opSet_mono _ (uniformDepth_le_E ht tx le_rfl le_rfl ep) bd,hit⟩

/-- A direct application for disjoint sets of places. The hypotheses
on a target z only constrain the depth of its expression. -/
theorem split_step (ht : primeP ≤ t) (tx : t ≤ x)
    (he : 0 < e) (ep : e ≤ P x)
    (S T : Finset (AllPlaces Ground)) (disj : Disjoint S T)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S ∪ T → Ideal.absNorm v.asIdeal ≤ P x)
    {z : Ground} (hz : RatFunc.C z ∈ opSet omegaK t) :
    ∃ a b : Ground, a+b=z ∧
      RatFunc.C a ∈ opSet omegaK (E x) ∧ RatFunc.C b ∈ opSet omegaK (E x + 1) ∧
      (∀ v ∈ S, placeNorm v a < (e:ℝ)⁻¹) ∧ ∀ v ∈ T, placeNorm v b < (e:ℝ)⁻¹ := by
  let u : AllPlaces Ground → Ground := fun v => if v ∈ S then 0 else z
  have short (v) (_ : v ∈ S ∪ T) : RatFunc.C (u v) ∈ opSet omegaK t := by
    unfold u
    split
    · rw [map_zero]
      exact opSet_zero _ _
    · exact hz
  obtain ⟨a,_,ha,hit⟩ := weak_step ht tx he ep (S ∪ T) cap u short ∅ (Nat.zero_le _)
  refine ⟨a,z-a,add_sub_cancel _ _,ha,?_,?_,?_⟩
  · rw [map_sub]
    exact opSet_sub (opSet_mono _ (tx.trans (E.grows _)) hz) ha
  · intro v hv
    simpa [u,hv] using hit v (Finset.mem_union_left _ hv)
  · intro v hv
    have no : v ∉ S := fun h => Finset.disjoint_left.mp disj h hv
    have h := hit v (Finset.mem_union_right _ hv)
    simp only [u, if_neg no] at h
    rw [← neg_sub, map_neg_eq_map]
    exact h

#print axioms uniformDepth_le_E
#print axioms weak_step
#print axioms split_step
end ConcreteF.CRT
