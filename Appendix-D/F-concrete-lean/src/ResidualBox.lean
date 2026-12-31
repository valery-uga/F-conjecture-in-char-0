import ResidualPad
import ResidualCoupling

/-!
# Box calculations for a round of the scalar experiment

The carrier of an expanded box records its actual component, which
also gives a witness for the desired single-draw coupling. The
principal scalar and its restriction to the reserved places are
compared directly in local coordinates.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic

structure Block (A : Type) {P : Type} (K : P → Type) where
  c : A → ℂ
  R : A → ℝ
  d : ∀ i, K i
  S : P → ℝ
  hR : ∀ i, 0 < R i
  hS : ∀ i, 0 < S i

variable {A P J : Type} {K : P → Type} [∀ v, NormedField (K v)]
    {T : Set P} {g : J → ∀ v, K v} {N : ℕ} {t δ : ℝ}

namespace Block
variable (B : Block A K)

def carrier : Set (Space A K) :=
  Set.univ.pi (fun i => closedBall (B.c i) (B.R i)) ×ˢ
    Set.univ.pi (fun i => closedBall (B.d i) (B.S i))

def RingAt (v : P) := ‖B.d v‖ ≤ 1 ∧ B.S v = 1

theorem ring_integral [∀ v, IsUltrametricDist (K v)]
    {x : Space A K} (hx : x ∈ B.carrier) (h : ∀ v ∈ T, B.RingAt v) : Integral T x := by
  intro v hv
  have dist := mem_closedBall.mp (hx.2 v (mem_univ _))
  have u := IsUltrametricDist.dist_triangle_max (x.2 v) (B.d v) 0
  rw [dist_zero_right,dist_zero_right] at u
  exact u.trans (max_le (dist.trans_eq (h v hv).2) (h v hv).1)

theorem carrier_arch {x : Space A K} (hx : x ∈ B.carrier) (v : A) :
    ‖x.1 v‖ ≤ ‖B.c v‖+B.R v := by
  have d := mem_closedBall.mp (hx.1 v (mem_univ _))
  rw [dist_eq_norm] at d
  have add := norm_add_le (x.1 v - B.c v) (B.c v)
  rw [sub_add_cancel] at add
  linarith only [d,add]

theorem carrier_fin {x : Space A K} (hx : x ∈ B.carrier) (v : P) :
    ‖x.2 v‖ ≤ ‖B.d v‖+B.S v := by
  have d := mem_closedBall.mp (hx.2 v (mem_univ _))
  rw [dist_eq_norm] at d
  have add := norm_add_le (x.2 v - B.d v) (B.d v)
  rw [sub_add_cancel] at add
  linarith only [d,add]

def moved (p : Space A K) : Block A K :=
  ⟨fun i => B.c i - p.1 i, B.R,fun i => B.d i - p.2 i,B.S,B.hR,B.hS⟩

theorem moved_ring [∀ v, IsUltrametricDist (K v)] {p : Space A K} {v : P}
    (h : B.RingAt v) (hp : ‖p.2 v‖ ≤ 1) : (B.moved p).RingAt v := by
  refine ⟨?_,h.2⟩
  change ‖B.d v - p.2 v‖ ≤ 1
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 (by simpa using hp))

def inflated [Fintype J] (T : Set P) (g : J → ∀ v, K v)
    (nz : ∀ i v, g i v ≠ 0) (n : Grid J N) : Block A K :=
  ⟨B.c,B.R,fun v => (radiusFactor A T g n).2 v * B.d v,
    fun v => ‖(radiusFactor A T g n).2 v‖ * B.S v,
    B.hR,fun v => mul_pos (norm_pos_iff.mpr (radiusFactor_nonzero T g nz n v)) (B.hS v)⟩

theorem inflated_off [Fintype J] (nz : ∀ i v, g i v ≠ 0) (n : Grid J N)
    {v : P} (hv : v ∉ T) :
    (B.inflated T g nz n).d v = B.d v ∧ (B.inflated T g nz n).S v = B.S v := by
  simp only [inflated,radiusFactor_off T g n hv,one_mul,norm_one,and_self]

theorem inflated_ring [Fintype J] (nz : ∀ i v, g i v ≠ 0) (n : Grid J N)
    {v : P} (hv : v ∉ T) (ring : B.RingAt v) : (B.inflated T g nz n).RingAt v := by
  obtain ⟨hd,hs⟩ := B.inflated_off nz n hv
  unfold RingAt
  rwa [hd,hs]

variable [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
    [∀ v, BorelSpace (K v)]

def law := boxLaw B.c B.R B.d B.S B.hS
instance probability : IsProbabilityMeasure B.law :=
  boxLaw_probability _ _ _ _ _ B.hR

theorem supported : ∀ᵐ x ∂B.law, x ∈ B.carrier :=
  boxLaw_supported _ _ _ _ _ B.hR

theorem finite {Y : Type} {r : Space A K → Y}
    (comp : ∀ D : Set (Space A K), IsCompact D → (r '' D).Finite) :
    FiniteSamples B.law r :=
  boxLaw_finiteSamples _ _ _ _ _ B.hR comp

theorem moved_law (p : Space A K) : shiftBy B.law p = (B.moved p).law :=
  boxLaw_shiftBy _ _ _ _ _ B.hR _

theorem inflated_law [Fintype J] (nz : ∀ i v, g i v ≠ 0) (n : Grid J N) :
    slice (gen A T g) (offset A T g N) B.law n = (B.inflated T g nz n).law := by
  have arch (v : A) : (radiusFactor A T g n).1 v ≠ 0 := by
    rw [radiusFactor_arch]
    exact one_ne_zero
  have eq := boxLaw_mul B.c B.R B.d B.S B.hS B.hR (radiusFactor A T g n) arch
    (radiusFactor_nonzero T g nz n)
  simp only [radiusFactor_arch,Pi.one_apply,one_mul,norm_one] at eq
  exact eq

variable [∀ v, IsUltrametricDist (K v)]

theorem integral_inv (h : ∀ v ∈ T, B.RingAt v) : Inv T B.law :=
  box_inv _ _ _ _ _ B.hR (fun v hv => (h v hv).2.ge)

theorem small_move (h0 : 0 < δ) (h1 : δ < 1/10)
    (le : 12*Fintype.card A*δ ≤ t) (z : Space A K)
    (arch : ∀ v, ‖z.1 v‖ ≤ δ*B.R v) (fin : ∀ v, ‖z.2 v‖ ≤ B.S v) :
    TV t B.law (shiftBy B.law z) :=
  boxLaw_move _ _ _ _ _ B.hR h0 h1 le z arch fin

theorem restricted (a : Space A K)
    (h0 : 0 < δ) (h1 : δ < 1/10) (le : 12*Fintype.card A*δ ≤ t)
    (arch : ∀ i, ‖a.1 i-1‖ * (‖B.c i‖+B.R i) ≤ δ*B.R i)
    (unit : ∀ i, i ∉ T → ‖a.2 i‖ = 1)
    (fin : ∀ i, i ∉ T → ‖a.2 i-1‖ * ‖B.d i‖ ≤ B.S i) :
    TV t (B.law.map (fun x => ((1,fun i => if i ∈ T then a.2 i else 1) : Space A K)*x))
      (B.law.map (fun x => a*x)) := by
  let b : ∀ i, K i := fun i => if i ∈ T then a.2 i else 1
  have pr : ∀ i, IsProbabilityMeasure (discLaw (B.c i) (B.R i)) :=
    fun i => discLaw_probability _ (B.hR i)
  have g (i : A) : TV (12*δ) ((discLaw (B.c i) (B.R i)).map (fun x => 1*x))
      ((discLaw (B.c i) (B.R i)).map (fun x => a.1 i*x)) := by
    simp only [one_mul,Measure.map_id']
    exact fun _ hf hb => discLaw_near_one (B.hR i) h0 h1 (arch i) hf hb
  have f (i : P) : TV 0 ((ballLaw (B.d i) (B.S i) (B.hS i)).map (fun x => b i*x))
      ((ballLaw (B.d i) (B.S i) (B.hS i)).map (fun x => a.2 i*x)) := by
    by_cases hi : i ∈ T
    · simp only [b,if_pos hi]
      exact TV.refl _
    have ha := unit i hi
    have nz : a.2 i ≠ 0 := norm_pos_iff.mp (one_pos.trans_eq ha.symm)
    have eq : (ballLaw (B.d i) (B.S i) (B.hS i)).map (fun x => a.2 i*x) =
        ballLaw (B.d i) (B.S i) (B.hS i) := by
      have z := ballLaw_map (B.d i) 0 nz (B.hS i)
      simp only [add_zero] at z
      rw [z]
      apply ballLaw_eq
      rw [ha,one_mul]
      symm
      apply IsUltrametricDist.closedBall_eq_of_mem
      rw [mem_closedBall,dist_eq_norm,← sub_one_mul,norm_mul]
      exact fin i hi
    simp only [b,if_neg hi,one_mul,Measure.map_id',eq]
    exact TV.refl _
  have u := TV.map_pi_map (F := fun (_ : A) (x : ℂ) => 1*x)
    (G := fun (i : A) x => a.1 i*x)
    (fun _ => measurable_const.mul measurable_id) (fun _ => measurable_const.mul measurable_id) g
  have v := TV.map_pi_map (F := fun (i : P) (x : K i) => b i*x)
    (G := fun (i : P) x => a.2 i*x)
    (fun _ => measurable_const.mul measurable_id) (fun _ => measurable_const.mul measurable_id) f
  have close := TV.map_prod_map
    (show Measurable (fun (x : A → ℂ) i => 1*x i) by fun_prop)
    (show Measurable (fun (x : ∀ i, K i) i => b i*x i) by fun_prop)
    (show Measurable (fun (x : A → ℂ) i => a.1 i*x i) by fun_prop)
    (show Measurable (fun (x : ∀ i, K i) i => a.2 i*x i) by fun_prop) u v
  apply close.mono
  refine le_trans (le_of_eq ?_) le
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

#print axioms inflated_law
#print axioms restricted
end Block
end ConcreteF.TriEnergy.Residual.Reservation
