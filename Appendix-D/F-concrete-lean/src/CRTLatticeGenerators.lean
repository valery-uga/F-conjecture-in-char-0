import CRTLatticeChecks

/-!
# A single generator list for every round of the experiment

Keep all the padded mesh indices and all the principal scalars masked
to their reserved finite places. Repetitions are allowed. Thus every
membership used by the geometry is supplied by a specific summand of
the finite index type before choosing a grid exponent.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual
open ConcreteF.TriEnergy.Residual.Reservation (gen)
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 4500
set_option maxHeartbeats 1450000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place}

def maskValue (U : Set ↥P) (x : Space P) : Space P :=
  (1,fun v => if v ∈ U then x.2 v else 1)

theorem mask_mul (U : Set ↥P) (x y : Space P) :
    maskValue U (x*y) = maskValue U x * maskValue U y := by
  apply Prod.ext
  · exact (one_mul _).symm
  funext v
  by_cases h : v ∈ U <;> simp [maskValue,h]

theorem mask_one (U : Set ↥P) : maskValue U 1 = 1 := by
  apply Prod.ext
  · rfl
  funext v
  simp [maskValue]

def mask (U : Set ↥P) (h : Idele P) : Idele P where
  val := maskValue U h.val
  inv := maskValue U (h⁻¹).val
  val_inv := by rw [← mask_mul, Units.mul_inv,mask_one]
  inv_val := by rw [← mask_mul, Units.inv_mul,mask_one]

theorem mask_cap (U : Set ↥P) {x : Space P} {b : ℝ} (hb : 1 ≤ b) (hc : Capped x b) :
    Capped (maskValue U x) b := by
  constructor
  · intro i
    change ‖(1:ℂ)‖ ≤ b
    rw [norm_one]
    exact hb
  intro v
  change ‖if v ∈ U then x.2 v else 1‖ ≤ b
  split
  · exact hc.2 v
  rw [norm_one]
  exact hb

variable {R I X : Type} [Fintype X] {S : R → I → Finset Groundˣ}
    {pairs : Finset (Ground × Ground)} {t : ℝ}
    (D : ∀ r, GroundDesign P (S r) pairs X t)
    (T : ∀ r, (D r).mesh.Net)

/-- All rounds, each containing exactly the two types of generators. -/
abbrev GenIndex := Σ r, ((D r).mesh.Index (T r)) ⊕ (Σ i, ↥(S r i))

def generators : GenIndex D T → Idele P
  | ⟨r,.inl s⟩ => paddedIdele (D r).mesh (T r) (D r).active s
  | ⟨r,.inr ⟨i,a⟩⟩ => mask ((D r).pool.sites i) (principal P a.val.ne_zero)

theorem generator_mesh (r : R) (s : (D r).mesh.Index (T r)) :
    ∃ l, generators D T l = paddedIdele (D r).mesh (T r) (D r).active s :=
  ⟨⟨r,.inl s⟩,rfl⟩

theorem generator_mask (r : R) (i : I) (a : ↥(S r i)) :
    ∃ l, (generators D T l).val =
      gen (InfinitePlace Ground) ((D r).pool.sites i) ((D r).pool.genVal i) a := by
  refine ⟨⟨r,.inr ⟨i,a⟩⟩,?_⟩
  apply Prod.ext
  · rfl
  funext v
  change (if v ∈ (D r).pool.sites i then (diagRing P a.val.val).2 v else 1) =
    (if v ∈ (D r).pool.sites i then (D r).pool.genVal i a v else 1)
  rw [(D r).principal]

variable [Fintype R] [Fintype I] {C : ℕ}

structure CommonBounds (D : ∀ r, GroundDesign P (S r) pairs X t)
    (T : ∀ r, (D r).mesh.Net) (C : ℕ) : Prop where
  big : primeP ≤ C
  sat : Saturated P
  cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ C
  rounds : Fintype.card R ≤ C
  slots : Fintype.card I ≤ C
  lists : ∀ r i, (S r i).card ≤ C
  indices : ∀ r, Fintype.card ((D r).mesh.Index (T r)) ≤ C
  data : ∀ r, DesignCaps (D r) C
  principals : ∀ r i (a : ↥(S r i)), Capped (principal P a.val.ne_zero).val C
  meshes : ∀ r s,
    Capped (paddedIdele (D r).mesh (T r) (D r).active s).val C ∧
    Capped ((paddedIdele (D r).mesh (T r) (D r).active s)⁻¹).val C

theorem generator_count_raw (bounds : CommonBounds D T C) :
    Fintype.card (GenIndex D T) ≤ C*(C+C*C) := by
  unfold GenIndex
  rw [Fintype.card_sigma]
  have inside (r : R) : Fintype.card (Σ i, ↥(S r i)) ≤ C*C := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (Fintype.card_coe (S r i)).trans_le (bounds.lists r i))).trans ?_
    rw [Finset.sum_const, Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ bounds.slots
  refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
      (Fintype.card_sum (α := (D r).mesh.Index (T r)) (β := Σ i, ↥(S r i))).trans_le
        (Nat.add_le_add (bounds.indices r) (inside r)))).trans ?_
  rw [Finset.sum_const, Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bounds.rounds

theorem generator_count (bounds : CommonBounds D T C) :
    Fintype.card (GenIndex D T) ≤ E C := by
  have x := Within.start (primeP_prime.two_le.trans bounds.big) (Nat.le_refl C)
  exact (generator_count_raw D T bounds).trans
    ((x.mul (x.add (x.mul x))).pay (Nat.le_trans (by decide) (budget100 bounds.big)))

theorem generator_cost (bounds : CommonBounds D T C) (l : GenIndex D T) :
    Capped (generators D T l).val C ∧ Capped ((generators D T l)⁻¹).val C := by
  have lo : (1:ℝ) ≤ C := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real bounds.big)
  rcases l with ⟨r,s|⟨i,a⟩⟩
  · exact bounds.meshes r s
  exact ⟨mask_cap _ lo (bounds.principals r i a),mask_cap _ lo ((bounds.data r).inverse i a)⟩

#print axioms generator_mask
#print axioms generator_count
#print axioms generator_cost
end ConcreteF.CRT.Lattice
