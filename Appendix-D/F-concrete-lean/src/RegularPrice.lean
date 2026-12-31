import RegularOffer

/-!
# Reciprocal accuracies for the joint pencil

The arithmetic constructor for a requested precision records a natural
upper bound on its reciprocal. Charging the integer ceiling in the same
step eliminates dependence on any later side or averaging law.
-/
open scoped Classical
open ExplicitCurve (P E)
open ConcreteF.CRT ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.JointWindow (factor level Valid)
noncomputable section
namespace ConcreteF.Windows.Regular
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
attribute [local irreducible] ConcreteF.primeP

structure Rate (t j : ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  estimate : ∃ n : ℕ, Within t j n ∧ z⁻¹ ≤ (n:ℝ)

variable {t i j k m n : ℕ} {z v : ℝ}

theorem p100 (h : primeP ≤ t) : 100 ≤ t := (by decide : 100 ≤ 256).trans (Price.large h)

theorem huge (h : primeP ≤ t) : 10^9 ≤ t :=
  (by decide : 10^9 ≤ 2^34).trans (Price.big h)

namespace Rate

theorem small (h : primeP ≤ t) (hz : (t:ℝ)⁻¹ ≤ z) : Rate t 0 z := by
  have p := WordEst.inv_pos_of (p100 h)
  exact ⟨p.trans_le hz,t,Within.start (primeP_prime.two_le.trans h) le_rfl,
    (inv_anti₀ p hz).trans_eq (inv_inv _)⟩

theorem of_inv (hn : Within t i n) (pos : 0 < n) : Rate t i (n:ℝ)⁻¹ :=
  ⟨inv_pos.mpr (Nat.cast_pos.mpr pos),n,hn,(inv_inv _).le⟩

theorem grow (r : Rate t i z) (hi : i ≤ j) : Rate t j z := by
  obtain ⟨n,a,b⟩ := r.estimate
  exact ⟨r.pos,n,a.grow hi,b⟩

theorem pay (r : Rate t i z) (hi : i ≤ t) : z⁻¹ ≤ (E t:ℝ) := by
  obtain ⟨n,a,b⟩ := r.estimate
  exact b.trans (Nat.cast_le.mpr (a.pay hi))

theorem lower (r : Rate t i z) (hi : i ≤ t) : (E t:ℝ)⁻¹ ≤ z :=
  (inv_anti₀ (inv_pos.mpr r.pos) (r.pay hi)).trans_eq (inv_inv _)

theorem ceil (r : Rate t i z) : Within t i ⌈z⁻¹⌉₊ := by
  obtain ⟨n,a,b⟩ := r.estimate
  exact a.weaken (Nat.ceil_le.mpr b)

theorem minimum (a : Rate t i z) (b : Rate t j v) : Rate t (i+j) (min z v) := by
  rcases le_total z v with h|h
  · rw [min_eq_left h]; exact a.grow (Nat.le_add_right _ _)
  rw [min_eq_right h]; exact b.grow (Nat.le_add_left _ _)

theorem multiply (a : Rate t i z) (b : Rate t j v) : Rate t (i+j+1) (z*v) := by
  obtain ⟨n,p,h⟩ := a.estimate
  obtain ⟨m,q,g⟩ := b.estimate
  refine ⟨mul_pos a.pos b.pos,n*m,p.mul q,?_⟩
  rw [mul_inv,Nat.cast_mul]
  exact mul_le_mul h g (inv_nonneg.mpr b.pos.le) (Nat.cast_nonneg _)

theorem divide (a : Rate t i z) (b : Within t j n) (v : 0 < n) :
    Rate t (i+j+1) (z/(n:ℝ)) := by
  rw [div_eq_mul_inv]
  exact a.multiply (of_inv b v)

theorem pow (a : Rate t i z) (hn : n ≤ t) : Rate t (i+1) (z^n) := by
  obtain ⟨k,h,c⟩ := a.estimate
  refine ⟨pow_pos a.pos _,k^n,h.pow (Within.start h.base hn),?_⟩
  rw [←inv_pow,Nat.cast_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr a.pos.le) c _

theorem by_num (a : Rate t i z) (v : ℝ) (g : v = n) (hv : 0 < n) (le : n ≤ t) :
    Rate t (i+1) (z/v) := by
  rw [g]
  obtain ⟨_,b,_⟩ := a.estimate
  exact a.divide (Within.start b.base le) hv

end Rate

variable {β τ η : ℝ}

def factorN (β τ : ℝ) := ⌈(16/(β*τ^2))^2⌉₊

theorem factor_cost (p : primeP ≤ t) (b : Rate t i β) (a : Rate t j τ) :
    Within t (i+(j+1)+1+1+1) (factorN β τ) := by
  have lo := p100 p
  have q := (((b.multiply (a.pow (show 2 ≤ t by omega))).by_num 16
    (by norm_num : (16:ℝ) = ((16:ℕ):ℝ)) (by decide) (by omega)).pow
      (show 2 ≤ t by omega)).ceil
  rw [←inv_pow,inv_div] at q
  exact q

theorem level_cost (p : primeP ≤ t) (b : Rate t i β) (a : Rate t j τ)
    (v : Valid β τ η) : Rate t (j+(0+(i+(j+1)+1+1+1)+1)+1) (level β τ) := by
  have c := factor_cost p b a
  have two := Within.start c.base c.base
  have pos : 0 < factorN β τ := Nat.cast_pos (α:=ℝ) |>.mp v.factor_pos
  have q := a.divide (two.mul c) (Nat.mul_pos (by decide) pos)
  rw [Nat.cast_mul,Nat.cast_ofNat] at q
  exact q

theorem rate_cost (p : primeP ≤ t) (b : Rate t i β) (a : Rate t j τ) (e : Rate t k η)
    (v : Valid β τ η) :
    Rate t (let l := i+(j+1)+1+1+1; (l + ((i+(j+1)+1+(0+(l+0+1)+1)+1)+k))+1+1)
      (JointWindow.input β τ η) := by
  have lo := p100 p
  have c := factor_cost p b a
  have pos : 0 < factorN β τ := Nat.cast_pos (α:=ℝ) |>.mp v.factor_pos
  have x := Rate.of_inv c pos
  have d := (Within.start c.base (by omega : 16 ≤ t)).mul (c.add (Within.start c.base c.base))
  have y := (b.multiply (a.pow (show 2 ≤ t by omega))).divide d (by omega)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat] at y
  have r := (x.minimum (y.minimum e)).by_num 5
    (by norm_num : (5:ℝ) = ((5:ℕ):ℝ)) (by decide) (by omega)
  exact r.pow (by omega)

#print axioms factor_cost
#print axioms level_cost
#print axioms rate_cost
end ConcreteF.Windows.Regular
