import CRTLatticeBox
import CRTLatticeCover
import ResidualProductMesh

/-!
# The finite multiplier mesh over the designated field

No compactness extraction enters the choice of the local grids. Each
finite coordinate uses reductions of the same pre-specified set of
short expressions, and every multiplier is a unit of the product ring.
-/
open scoped Classical NumberField
open NumberField RationalSections
open RationalSections.Localization (placeMap)
open ConcreteF.TriEnergy.Residual
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1200000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

abbrev Mesh (P : Finset Place) := BoxMesh (InfinitePlace Ground) (fun v : ↥P => Local v.val)

variable {P : Finset Place} (M : Mesh P) {t : ℕ}

def meshNet (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (vBound : ∀ v, M.V v ≤ t) (eBound : ∀ v, (M.E v*M.threshold v)⁻¹ ≤ t) : M.Net := by
  refine ⟨fun v => (net t).image (placeMap (.inr v.val)),?_⟩
  intro v x h
  obtain ⟨a,ha,close⟩ := finite_net ht cap v x (h.trans (vBound v))
  have pos := mul_pos (M.hE v) (M.threshold_pos v)
  exact ⟨_,Finset.mem_image_of_mem _ ha,
    close.le.trans ((inv_anti₀ (inv_pos.mpr pos) (eBound v)).trans_eq (inv_inv _))⟩

theorem meshNet_card (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (vBound : ∀ v, M.V v ≤ t) (eBound : ∀ v, (M.E v*M.threshold v)⁻¹ ≤ t) (v) :
    ((meshNet M ht cap vBound eBound).val v).card ≤ (opSet omegaK (netDepth t)).card :=
  Finset.card_image_le.trans (net_card _)

variable (T : M.Net)

def meshIdele (s : M.Index T) : Idele P where
  val := M.multiplier T s
  inv := (fun v => ((M.multiplier T s).1 v)⁻¹,fun v => ((M.multiplier T s).2 v)⁻¹)
  val_inv := by
    apply Prod.ext
    · funext i
      exact mul_inv_cancel₀ ((M.nonzero T s).1 i)
    · funext v
      exact mul_inv_cancel₀ ((M.nonzero T s).2 v)
  inv_val := by
    apply Prod.ext
    · funext i
      exact inv_mul_cancel₀ ((M.nonzero T s).1 i)
    · funext v
      exact inv_mul_cancel₀ ((M.nonzero T s).2 v)

theorem meshIdele_val (s : M.Index T) :
    (meshIdele M T s).val = M.multiplier T s := rfl

theorem meshIdele_action (s : M.Index T) (x : Space P) :
    meshIdele M T s • x = M.multiplier T s * x := rfl

theorem mesh_finite_bound (s : M.Index T) (v : ↥P) :
    ‖(meshIdele M T s).val.2 v‖ ≤ max 1 (M.V v) ∧
    ‖((meshIdele M T s)⁻¹).val.2 v‖ ≤ max 1 (M.threshold v)⁻¹ :=
  ballGrid_bounds (M.threshold_pos v) (s.2 v)

theorem mesh_split {c : ComplexArch} {R : InfinitePlace Ground → ℝ}
    {d : Locals P} {S : ↥P → ℝ} {ε : ℝ}
    (hS : ∀ i, 0 < S i) (h : M.Admits c R d S)
    (le : (26*Fintype.card (InfinitePlace Ground) + 2*Fintype.card ↥P)*M.a ≤ ε) :
    Split ε (fun s x => meshIdele M T s • x) (box c R d S hS) M.reference :=
  M.boxLaw_mesh T hS h le

theorem disc_card (mesh : ℝ) (n : ℕ) :
    (discGrid mesh n).card ≤ (2*n+1)^2+1 := by
  let I := Finset.Icc (-(n:ℤ)) (n:ℤ)
  let S := (I ×ˢ I).image (discPoint mesh)
  have e : I.card = 2*n+1 := by rw [show I = _ from rfl,Int.card_Icc]; omega
  refine (Finset.card_insert_le 1 (S.erase 0)).trans (Nat.add_le_add_right ?_ _)
  apply (Finset.card_le_card (Finset.erase_subset _ _)).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_product,e,sq]

def gridSize (i : InfinitePlace Ground) := discSize M.a (M.e i) (M.b i) (M.U i)

def indexCap (d : ℕ) :=
  (∏ i : InfinitePlace Ground, ((2*gridSize M i+1)^2 + 1)) * ((d+1)^P.card)

theorem meshIndex_bound {d : ℕ} (hT : ∀ v, (T.val v).card ≤ d) :
    Fintype.card (M.Index T) ≤ indexCap M d := by
  unfold BoxMesh.Index indexCap
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  refine Nat.mul_le_mul ?_ ?_
  · refine Finset.prod_le_prod' fun i _ => ?_
    rw [Fintype.card_coe]
    exact disc_card _ _
  · rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod' fun v _ => ?_
    rw [Fintype.card_coe]
    exact (ballGrid_card _ _ _).trans (Nat.add_le_add_right (hT v) _)

theorem meshIndex_card (ht : primeP ≤ t) (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ t)
    (vBound : ∀ v, M.V v ≤ t) (eBound : ∀ v, (M.E v*M.threshold v)⁻¹ ≤ t) :
    Fintype.card (M.Index (meshNet M ht cap vBound eBound)) ≤
      indexCap M (opSet omegaK (netDepth t)).card :=
  meshIndex_bound M _ (meshNet_card M ht cap vBound eBound)

#print axioms meshNet
#print axioms meshIndex_card
#print axioms mesh_split
end ConcreteF.CRT.Lattice
