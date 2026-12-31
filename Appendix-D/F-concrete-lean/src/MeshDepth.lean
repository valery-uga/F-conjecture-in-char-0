import MeshSize

/-! Depth costs of the endpoint instructions and the four fixed observation requests. -/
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

theorem bit_short (y : Bool) (d) : Short d (bit y) := by
  cases y
  · exact Short.zero _
  exact Short.one _

theorem slope_short (y : Bool) (hz : Short d z) (hm : M ≤ d) :
    Short (d+3) (slope M y z) :=
  ((hz.add (bit_short y _)).sub (Short.one _)).div
    (((Short.nat hm).sub (bit_short y _)).mono (Nat.le_succ _))

theorem move_short (y : Bool) (hz : Short d z) (hm : M ≤ d) (hs : Short d s₀) :
    Short (d+5) (s₀+slope M y z*(s₀-bit y)) :=
  (hs.mono (Nat.le_add_right _ 4)).add ((slope_short y hz hm).mul
    ((hs.sub (bit_short y _)).mono (Nat.le_add_right _ 2)))

theorem end_short (y : Bool) (hz : Short d z) (hm : M ≤ d) (hs : Short d s₀) :
    endPt s₀ M y z ∈ opSet omegaK (d+6) := by
  have hw := W_mem hs
  have half := opSet_sub hw (bit_short y (d+1))
  have a := opSet_mul (slope_short y hz hm) (opSet_mono _ (Nat.le_succ _) half)
  exact opSet_mono _ (Nat.le_succ _) (opSet_add (opSet_mono _ (Nat.le_add_right _ 3) hw) a)

def fixed (s : ℚ) (χ : R → Fin 4) :=
  χ (W s) = χ X ∧ χ (s:R) = χ 0 ∧ χ (1+(s:R)) = χ 1 ∧ χ (Dom.mark s (1+s)) = χ 0

theorem four (cfg : Start l D S M) (fit : S+3 ≤ n) (obs : Quiet T A 0 l n ε) :
    mass T.wt (fun i => A i ∧ ¬fixed (radius S) (T.colors i)) ≤ 4*ε := by
  let q := radius S
  have zs : Short (S+1) q := (Short.nat (le_refl S)).inv
  have aq := zs.mono (by omega : S+1 ≤ n)
  have ab : |q| ≤ radius l := by
    rw [abs_of_pos cfg.step.1]
    linarith only [cfg.step.1,cfg.step.2.1]
  have zz : |(0:ℚ)| ≤ radius l := by rw [abs_zero]; exact (radius_pos cfg.big).le
  have mag : |-q*q| ≤ radius l := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ab.trans cfg.step.2.2)).trans ab
  have z := Short.zero n
  have b := zs.neg.mono (by omega : S+2 ≤ n)
  have nb : |-q| ≤ radius l := by rwa [abs_neg]
  have w1 := obs 0 0 q z aq zz ab
  have w2 := obs 1 q (-q) aq b ab nb
  have w3 := obs 2 q 0 aq z ab zz
  have w4 := obs 1 (-q) (-q*q) b ((zs.neg.mul (zs.mono (Nat.le_succ _))).mono fit) nb mag
  simp_rw [test_w] at w1
  simp_rw [test_s] at w2
  simp_rw [test_one] at w3
  simp_rw [first_end] at w4
  have eq : center 0 0 = X := by simp [center,W]
  simp_rw [eq] at w1
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn (mass_or T.wt_nn w1 w2)
    (mass_or T.wt_nn w3 w4)).trans_eq (by ring))
  rintro i ⟨on,no⟩
  by_contra bad
  exact no ⟨Classical.byContradiction fun h => bad (.inl (.inl ⟨on,h⟩)),Classical.byContradiction fun h => bad (.inl (.inr ⟨on,h⟩)),
    Classical.byContradiction fun h => bad (.inr (.inl ⟨on,h⟩)),Classical.byContradiction fun h => bad (.inr (.inr ⟨on,h⟩))⟩

#print axioms four
end ConcreteF.Windows.Arch.Mesh

