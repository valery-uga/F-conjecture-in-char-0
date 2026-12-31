import CRTLatticeGridStep

/-!
# One simultaneous quadrature scale for every exponent in a finite grid

This construction is fixed before choosing a grid point or an auxiliary
principal dilation. The same integers m and n work for the entire list.
-/
open scoped Classical NumberField
open NumberField ExplicitCurve
open ConcreteF.TriEnergy.Residual.Cyclic
noncomputable section
namespace ConcreteF.CRT.Lattice
set_option exponentiation.threshold 2048
set_option maxRecDepth 3900
set_option maxHeartbeats 1600000
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {P : Finset Place} {B N : ℕ} {J : Type} [Fintype J]

structure GridControl (B : ℕ) (G : J → Idele P) (N : ℕ) where
  m : ℕ
  n : ℕ
  hm : 0 < m
  hn : 0 < n
  suit : Suitable P m
  m_le : m ≤ E B
  n_le : n ≤ E B
  errArch : ∀ g : Grid J N, ∀ v, archError m n (point G g) v ≤ ((B:ℝ)^5)⁻¹
  errFin : ∀ g : Grid J N, ∀ v, finiteError m (point G g) v ≤ ((B:ℝ)^5)⁻¹
  auxArch : ∀ g : Grid J N, ∀ a : Idele P, Capped (a⁻¹).val B →
    ∀ v, archError m n (point G g * a) v ≤ ((B:ℝ)^5)⁻¹
  auxFin : ∀ g : Grid J N, ∀ a : Idele P, Capped (a⁻¹).val B →
    ∀ v, finiteError m (point G g * a) v ≤ ((B:ℝ)^5)⁻¹
  short : ∀ g : Grid J N, ∀ x : Space P, Capped x B →
    RatFunc.C (r hm hn (point G g) x) ∈ opSet omegaK (E (E (E B)))

theorem grid_sample_cost (ht : primeP ≤ B) : gridCap B * B ≤ E B := by
  have large := budget100 ht
  have lo := primeP_prime.two_le.trans ht
  have x := Within.start lo (Nat.le_refl B)
  have one := Within.start lo (show 1 ≤ B by omega)
  exact (((x.pow (x.add one)).pow x).mul x).pay (Nat.le_trans (by decide) large)

theorem grid_amp (ht : primeP ≤ B) (G : J → Idele P) (hj : Fintype.card J ≤ B)
    (hN : N ≤ B) (cost : ∀ i, Capped ((G i)⁻¹).val B) (g : Grid J N)
    (a : Idele P) (ca : Capped (a⁻¹).val B) :
    Capped ((point G g * a)⁻¹).val ((gridCap B:ℝ)*B) := by
  rw [mul_inv, Units.val_mul]
  exact (grid_inv_cap ht G hj hN cost g).mul ca (Nat.cast_nonneg _)

def gridControl (sat : Saturated P) (ht : primeP ≤ B)
    (cap : ∀ v ∈ P, Ideal.absNorm v.asIdeal ≤ B)
    (G : J → Idele P) (hj : Fintype.card J ≤ B) (hN : N ≤ B)
    (cost : ∀ i, Capped (G i).val B ∧ Capped ((G i)⁻¹).val B) :
    GridControl B G N := by
  let m := mesh P (eta B)
  let n := denominator P (eta B)
  have hm : 0 < m := mesh_pos _ _
  have hn : 0 < n := denominator_pos _ _
  obtain ⟨_,ms,ns⟩ := eta_budget ht cap
  have inv (i) := (cost i).2
  have one : (1:ℝ) ≤ B := (by norm_num : (1:ℝ) ≤ 100).trans (budget_real ht)
  have raw (g : Grid J N) : Capped ((point G g)⁻¹).val ((gridCap B:ℝ)*B) :=
    (grid_inv_cap ht G hj hN inv g).mono (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
  have ae (h : Idele P) (bound : Capped (h⁻¹).val ((gridCap B:ℝ)*B))
      (v : InfinitePlace Ground) : archError m n h v ≤ ((B:ℝ)^5)⁻¹ :=
    eta_bound ht (norm_nonneg _) (bound.1 v) (mesh_arch P (eta_pos ht))
  have fe (h : Idele P) (bound : Capped (h⁻¹).val ((gridCap B:ℝ)*B))
      (v : ↥P) : finiteError m h v ≤ ((B:ℝ)^5)⁻¹ :=
    eta_bound ht (norm_nonneg _) (bound.2 v) (mesh_finite (eta_pos ht) v)
  refine ⟨m,n,hm,hn,mesh_suitable sat _,ms,ns,
    fun g => ae _ (raw g), fun g => fe _ (raw g),
    fun g a ca => ae _ (grid_amp ht G hj hN inv g a ca),
    fun g a ca => fe _ (grid_amp ht G hj hN inv g a ca),?_⟩
  intro g x hx
  have amp := grid_cap ht G hj hN (fun i => (cost i).1) g
  have sz : Capped (point G g • x) (E B) :=
    (amp.mul hx (Nat.cast_nonneg _)).mono (by exact_mod_cast grid_sample_cost ht)
  exact fullRound_short (ht.trans (E.grows _)) (fun v hv => (cap v hv).trans (E.grows _))
    hm hn ms ns _ sz.1 sz.2

#print axioms gridControl
end ConcreteF.CRT.Lattice
