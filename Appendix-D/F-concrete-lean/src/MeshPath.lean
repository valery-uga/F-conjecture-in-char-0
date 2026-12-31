import MeshNear

/-! The rational subdivision and uniform size bounds for each adjacent pair. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Mesh
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}

structure Path (s : ℚ) (M L N : ℕ) : Prop where
  big : 100 ≤ M
  pos : 0 < s
  upper : s ≤ 1
  gap : 1 ≤ (M:ℚ)*s
  room : 10*(M+4) ≤ L
  fine : 100*(M+1)^4*L ≤ N

def node (s : ℚ) (M N i : ℕ) := 1+s + (i:ℚ)/N*(M-1-s)

variable {t₀ : ℚ}
namespace Path
variable (cfg : Path s₀ M L N)
include cfg

theorem lm : 0 < L := (by have := cfg.room; omega)
theorem nm : 0 < N :=
  (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 100) (pow_pos (Nat.succ_pos M) _)) cfg.lm).trans_le cfg.fine

theorem bounds : 0 ≤ (M:ℚ)-1-s₀ ∧ (M:ℚ)-1-s₀ ≤ M := by
  have h : (100:ℚ) ≤ M := by exact_mod_cast cfg.big
  constructor <;> linarith only [cfg.pos,cfg.upper,h]

theorem end_eq : node s₀ M N N = M := by
  have n : (0:ℚ) < N := Nat.cast_pos.mpr cfg.nm
  rw [node,div_self n.ne']
  ring

theorem within {i : ℕ} (h : i ≤ N) : Dom.Range M (node s₀ M N i) := by
  have n : (0:ℚ) < N := Nat.cast_pos.mpr cfg.nm
  have p : 0 ≤ (i:ℚ)/N := by positivity
  have q : (i:ℚ)/N ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr h) n.le
  have a := mul_nonneg p cfg.bounds.1
  have b := mul_le_of_le_one_left cfg.bounds.1 q
  unfold node
  refine ⟨by linarith only [a,cfg.pos],by linarith only [b],?_⟩
  exact cfg.gap.trans (mul_le_mul_of_nonneg_left (by linarith only [a]) (Nat.cast_nonneg _))

theorem step_bound (i : ℕ) : |node s₀ M N (i+1) - node s₀ M N i| ≤ (M:ℚ)/N := by
  have n : (0:ℚ) < N := Nat.cast_pos.mpr cfg.nm
  rw [node,node,Nat.cast_add,Nat.cast_one,show 1+s₀+((i:ℚ)+1)/N*(M-1-s₀) -
    (1+s₀+(i:ℚ)/N*(M-1-s₀)) = (M-1-s₀)/N by ring,abs_of_nonneg (div_nonneg cfg.bounds.1 n.le)]
  exact div_le_div_of_nonneg_right cfg.bounds.2 n.le

omit cfg in
theorem left_short (hs : Short d s₀) (Mle : M ≤ d) (Nle : N ≤ d)
    {i : ℕ} (hi : i ≤ N) : Short (d+4) (node s₀ M N i) := by
  have a := (Short.nat (hi.trans Nle)).div (Short.nat Nle)
  have b := ((Short.nat Mle).sub (Short.one _)).sub (hs.mono (Nat.le_succ _))
  exact (((Short.one d).add hs).mono (Nat.le_add_right _ 2)).add ((a.mono (Nat.le_succ _)).mul b)

end Path

#print axioms Path.step_bound
end ConcreteF.Windows.Arch.Mesh

