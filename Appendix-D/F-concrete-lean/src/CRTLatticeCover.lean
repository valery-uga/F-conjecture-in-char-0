import CRTLatticeReady

/-!
# Finite nets of field elements in the actual completions

The same finite set of constants suffices for every finite prime of
bounded norm and for every archimedean place. A target with magnitude
≤ t is treated as one coordinate of a bounded point. The other finite
coordinates may be taken to be zero. At a finite place the archimedean
denominator N can be set to 1.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open RationalSections.Localization (placeMap)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1000000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

def rawDepth (t : ℕ) := E (E (E t))
def netDepth (t : ℕ) := rawDepth t + 1
def net (t : ℕ) : Finset Ground :=
  (opSet omegaK (netDepth t)).preimage RatFunc.C RatFunc.C_injective.injOn

theorem mem_net {t : ℕ} {x : Ground} :
    x ∈ net t ↔ RatFunc.C x ∈ opSet omegaK (netDepth t) := by
  rw [net,Finset.mem_preimage]

theorem net_card (t : ℕ) : (net t).card ≤ (opSet omegaK (netDepth t)).card := by
  rw [← Finset.card_image_of_injective _ RatFunc.C_injective]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact mem_net.mp ha

theorem opSet_card_step_E (d : ℕ) (hd : primeP ≤ d) : (opSet omegaK d).card ≤ E d := by
  have p : 100 ≤ d := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans hd)
  have pos : 0 < Budget.T d d := Nat.lt_of_lt_of_le (by decide : 0 < 6) (Budget.T_ge p d)
  exact (Budget.card_le_T omegaK p).trans ((Nat.le_mul_of_pos_right _ pos).trans
    ((Budget.degree_le_P p).trans (Budget.ground_le_E d)))

theorem net_card_budget {t : ℕ} (ht : primeP ≤ t) : (net t).card ≤ E (netDepth t) :=
  (net_card t).trans (opSet_card_step_E _
    ((((ht.trans (E.grows t)).trans (E.grows _)).trans (E.grows _)).trans (Nat.le_succ _)))

variable {P : Finset Place} {t : ℕ} {b d : ℝ}

theorem mesh_budget_any (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t) :
    mesh P t ≤ E t ∧ denominator P t ≤ E t := by
  have b : 100 ≤ t := (show 100 ≤ 2^816 by decide +kernel).trans (primeP_large.le.trans ht)
  have lo : 2 ≤ t := (by decide : 2 ≤ 100).trans b
  have x := Within.start lo (Nat.le_refl t)
  have one := Within.start lo ((by decide : 1 ≤ 100).trans b)
  have d := dimWithin ht
  have M := ((x.factorial.pow d).pow x).weaken (mesh_bound cap t)
  have N := ((d.mul M).mul x).add one
  exact ⟨M.pay (Nat.le_trans (by decide) b),N.pay (Nat.le_trans (by decide) b)⟩

theorem finite_net (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (v : ↥P) (x : Local v.val) (h : ‖x‖ ≤ (t:ℝ)) :
    ∃ a ∈ net t, ‖placeMap (.inr v.val) a - x‖ < (t:ℝ)⁻¹ := by
  let y : Locals P := Pi.single v x
  let z : Space P := (0,y)
  have h₁ : ∀ i, ‖z.1 i‖ ≤ (E t:ℝ) := by
    intro i
    change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]
    exact Nat.cast_nonneg _
  have h₂ : ∀ u, ‖z.2 u‖ ≤ (E t:ℝ) := by
    intro u
    change ‖(Pi.single v x : Locals P) u‖ ≤ _
    by_cases eq : u = v
    · subst u
      rw [Pi.single_eq_same]
      exact h.trans (Nat.cast_le.mpr (E.grows _))
    rw [Pi.single_eq_of_ne eq,norm_zero]
    exact Nat.cast_nonneg _
  have ty := primeP_prime.one_lt.le.trans ht
  have short := fullRound_short (ht.trans (E.grows _))
    (fun i hi => (cap i hi).trans (E.grows _))
    (mesh_pos P t) (show 0 < 1 by decide) (mesh_budget_any ht cap).1
    (ty.trans (E.grows _)) z h₁ h₂
  refine ⟨_, mem_net.mpr (opSet_mono _ (Nat.le_succ _) short), ?_⟩
  have er := (fullRound_finite_error (mesh_pos P t) (show 0 < 1 by decide) z v).trans_lt
    (mesh_finite ty v)
  rw [norm_sub_rev,show z.2 v = x from Pi.single_eq_same _ _] at er
  exact er

theorem complex_net (ht : primeP ≤ t) (v : InfinitePlace Ground) (x : ℂ)
    (h : ‖x‖ ≤ (t:ℝ)) :
    ∃ a ∈ net t, ‖v.embedding a - x‖ < (t:ℝ)⁻¹ := by
  let z : Space ∅ := (fun _ => x,0)
  have cap : ∀ p ∈ (∅ : Finset Place), Ideal.absNorm p.asIdeal ≤ t := by simp
  have h₁ : ∀ i, ‖z.1 i‖ ≤ (E t:ℝ) := fun _ => h.trans (Nat.cast_le.mpr (E.grows _))
  have h₂ : ∀ u, ‖z.2 u‖ ≤ (E t:ℝ) := fun u => False.elim (Finset.notMem_empty _ u.property)
  have ty := primeP_prime.one_lt.le.trans ht
  have size := mesh_budget_any ht cap
  let N := denominator ∅ t
  let a := fullRound ∅ (mesh_pos ∅ t) (denominator_pos ∅ t) z
  have short : RatFunc.C a ∈ opSet omegaK (rawDepth t) :=
    fullRound_short (ht.trans (E.grows _)) (fun i hi => (cap i hi).trans (E.grows _))
      (mesh_pos ∅ t) (denominator_pos ∅ t) size.1 size.2 z h₁ h₂
  have alt : (N:RatFunc Ground) ∈ opSet omegaK (rawDepth t) :=
    opSet_mono _ (size.2.trans ((E.grows _).trans (E.grows _))) (nat_depth _ _)
  have err := (fullRound_arch_error (mesh_pos ∅ t) (denominator_pos ∅ t) z v).trans_lt
    (mesh_arch ∅ ty)
  refine ⟨a/N, ?_, ?_⟩
  · rw [mem_net,map_div₀,map_natCast]
    exact opSet_div short alt
  · rw [norm_sub_rev,map_div₀,map_natCast]
    exact err

theorem finite_cover_at (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (v : ↥P) (hb : b ≤ (t:ℝ)) (hd : 0 < d) (inv : d⁻¹ ≤ (t:ℝ)) :
    ∃ S : Finset (Local v.val), (∀ x, ‖x‖ ≤ b → ∃ y ∈ S, ‖y-x‖ ≤ d) ∧
      S.card ≤ (opSet omegaK (netDepth t)).card := by
  exact ⟨(net t).image (placeMap (.inr v.val)),fun x h => by
    obtain ⟨a,ha,close⟩ := finite_net ht cap v x (h.trans hb)
    exact ⟨_,Finset.mem_image_of_mem _ ha,
      close.le.trans ((inv_anti₀ (inv_pos.mpr hd) inv).trans_eq (inv_inv _))⟩,
    Finset.card_image_le.trans (net_card _)⟩

theorem complex_cover_at (ht : primeP ≤ t) (v : InfinitePlace Ground)
    (hb : b ≤ (t:ℝ)) (hd : 0 < d) (inv : d⁻¹ ≤ (t:ℝ)) :
    ∃ S : Finset ℂ, (∀ x, ‖x‖ ≤ b → ∃ y ∈ S, ‖y-x‖ ≤ d) ∧
      S.card ≤ (opSet omegaK (netDepth t)).card := by
  exact ⟨(net t).image v.embedding,fun x h => by
    obtain ⟨a,ha,close⟩ := complex_net ht v x (h.trans hb)
    exact ⟨_,Finset.mem_image_of_mem _ ha,
      close.le.trans ((inv_anti₀ (inv_pos.mpr hd) inv).trans_eq (inv_inv _))⟩,
    Finset.card_image_le.trans (net_card _)⟩

#print axioms finite_cover_at
#print axioms complex_cover_at
end ConcreteF.CRT.Lattice
