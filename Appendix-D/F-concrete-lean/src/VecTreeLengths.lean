import VecTreePort
import SpectralPair
import VecTreeMatch
import SpectralRelative

/-!
# Explicit rounding of the lengths and step counts

N is the number of levels divided by three. The first word length is
one. The next length grows with the accumulated length at earlier
levels. The base separation and generator size bound are integer inputs.
-/
noncomputable section
namespace ConcreteF.TriEnergy.Tree
namespace Lengths

def countLevels (S : Type*) [Fintype S] (t : ℝ) :=
  ⌈4 * (Fintype.card S : ℝ) / t⌉₊ + 1

def countStages (S : Type*) [Fintype S] (t : ℝ) :=
  ⌈2 * (Fintype.card S : ℝ) / (unitRate S t)^2⌉₊ + 1

def exponents (N B C : ℕ) (u : ℝ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 =>
    let tot := (exponents N B C u j).2
    let e := C+2*B*tot
    let n := ⌈(10:ℝ)*(↑(1+e*(3*N) : ℕ))/u⌉₊ + 1
    (n,tot+n)

theorem total (N B C : ℕ) (u : ℝ) (j : ℕ) :
    (exponents N B C u j).2 =
      ∑ i ∈ Finset.range (j+1), (exponents N B C u i).1 := by
  induction j with
  | zero => simp [exponents]
  | succ j ih =>
    calc
      _ = (exponents N B C u j).2 + (exponents N B C u (j+1)).1 := by simp only [exponents]
      _ = _ := by rw [Finset.sum_range_succ,← ih]

theorem ceiling_step {a b : ℝ} (hb : 0 < b) :
    a ≤ ((⌈a/b⌉₊+1 : ℕ) : ℝ) * b := by
  apply (div_le_iff₀ hb).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

def make (S : Type*) [Fintype S] [Nonempty S] {t : ℝ} (ht : 0 < t)
    (B C : ℕ) : Lengths S t where
  N := countLevels S t
  npos := Nat.succ_pos _
  ties := ceiling_step ht
  stages := countStages S t
  stages_pos := Nat.succ_pos _
  many := ceiling_step (pow_pos (unitRate_pos S ht) 2)
  radial j := C + 2*B*(exponents (countLevels S t) B C (unitRate S t) j).2
  lengths j := (exponents (countLevels S t) B C (unitRate S t) j).1
  positive j := by
    cases j with
    | zero => exact Nat.succ_pos _
    | succ j => rw [exponents]; exact Nat.succ_pos _
  long j _ := by
    rw [exponents, mul_comm (unitRate S t)]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 10)
      (Nat.cast_nonneg _)).trans (ceiling_step (unitRate_pos S ht))

#print axioms total
#print axioms make
end Lengths
end ConcreteF.TriEnergy.Tree

/-!
# From finite power words and single-draw experiments to both side outputs

Both experiments at every stage are supplied before the selection of
the successful stage. This theorem therefore requires no independent
hypothesis about almost invariance of amplitude averages or about the
difference of the two energies.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Spectral ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Tree
variable {k S U J : Type*} [Field k] [Fintype S] [Fintype U]
    {T : Table k} {t : ℝ} {o : Offer kˣ J} {z : k} {e d : ℕ}

namespace Lengths
variable (p : Lengths S t) (g : S → U → kˣ) (sign r : S → U)

abbrev CommonTarget (o : Offer kˣ J) (n : ℕ) (ξ : ScalarLaw z e t) :=
  Common o (p.q U n) (p.x g n) (fun v => g v (sign v)) (fun v => g v (r v))
    (p.radial n) p.N ξ

abbrev SeparateTarget (o : Offer kˣ J) (n : ℕ) (ξ : ScalarLaw z e t) :=
  Separate o (p.q U n) (p.x g n) (fun v => g v (sign v)) (fun v => g v (r v))
    (p.radial n) p.N ξ

def Prepared (T : Table k) (o : Offer kˣ J) (z : k) (e : ℕ) : Prop :=
  ∀ j < p.stages,
    PairExperiment T o (p.CommonTarget (z := z) (e := e) g sign r o j) ∧
    PairExperiment T o (p.SeparateTarget (z := z) (e := e) g sign r o j)

theorem Prepared.lower {p : Lengths S t} {g : S → U → kˣ} {sign r : S → U}
    (ready : p.Prepared g sign r T o z e) : PairArithmetic T o z e t :=
  Experiment.drop (ready 0 p.stages_pos).1

theorem paired_output (v₀ : S) (test : T.tests z d)
    (bd : T.Boundary z d) (ex : d*(T.expand z d).card ≤ (d+1)*T.core.card)
    (hd : 0 < d) (sm : 1/(d:ℝ) ≤ t) (lim : e+3 ≤ d)
    (ht : 0 < t) (small : t ≤ 1/1024)
    (a : PairMinima T o t) (ready : p.Prepared g sign r T o z e)
    (Y : Cut S → Finset kˣ) (φ : S → kˣ → kˣ)
    (inc : requested Y φ ⊆ o.tests) (need : ∀ v, liftNeeded Y φ v ⊆ generators g v) :
    ∃ j < p.stages, ∀ i : Fin 2,
      let D := pairAction k i
      let c := pieces T D (p.q U j) (p.x g j) v₀ (a.b i)
      PairOutput T (a.b i) c t ∧ PairMotion T c t (fun C => (Y C).image D) ∧
        ∀ v y, |c v y| ≤ 1 := by
  let _ : Nonempty S := ⟨v₀⟩
  obtain ⟨j,hj,port,ok⟩ := p.selected test ht a g sign r
  obtain ⟨common,other⟩ := ready j hj
  have u := unitRate_pos S ht
  exact ⟨j,hj,pair_from_experiments v₀ test bd ex hd sm lim ht small
    p.npos p.ties (p.law U j) a (by positivity : 0 ≤ 9*unitRate S t) ok
    (unitRate_cost S ht) common other Y φ inc need port⟩

end Lengths
#print axioms Lengths.Prepared.lower
#print axioms Lengths.paired_output
end ConcreteF.TriEnergy.Tree

/-!
# The leading-target ratio test for coupled scalar draws

All data at a given place may be scaled by the same nonzero factor.
The three estimates required of the arithmetic data are the per-draw
relative error, the separation of different levels and accuracy of the
lifted ratio. The tests themselves can be specified without the coupling.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k S A J : Type*} [Field k] [Fintype A] {t δ : ℝ} {e : ℕ} {z : k}

def leadValue (x y : k) (i j : ℕ) := if i < j then y else -x

theorem larger_difference (p : AbsoluteValue k ℝ)
    {x y u v : k} (hu : u ≠ 0)
    (hx : p (x/u-1) ≤ δ) (hy : p (y/v-1) ≤ δ) (hd : δ ≤ 1) (small : p (u/v) ≤ δ) :
    p ((y-x)/v - 1) ≤ 3*δ := by
  have e : (y-x)/v-1 = (y/v-1) + -(x/u*(u/v)) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hu,sub_div]
    ring
  rw [e]
  refine (p.add_le _ _).trans ?_
  rw [map_neg_eq_map,map_mul]
  have prod := mul_le_mul ((relative_to_one p hx).trans
    (show 1+δ ≤ 2 by linarith only [hd])) small (p.nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [hy,prod]

theorem leading_diff (p : AbsoluteValue k ℝ)
    {x y : k} (u v : kˣ) {a b : ℕ} (ne : a ≠ b)
    (hx : p (x/(u:k)-1) ≤ δ) (hy : p (y/(v:k)-1) ≤ δ) (hd : δ ≤ 1)
    (uv : a < b → p ((u:k)/(v:k)) ≤ δ) (vu : b < a → p ((v:k)/(u:k)) ≤ δ) :
    p ((y-x)/leadValue (u:k) (v:k) a b - 1) ≤ 3*δ := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [leadValue,if_pos h]
    exact larger_difference p u.ne_zero hx hy hd (uv h)
  rw [leadValue,if_neg h.not_gt,div_neg,← neg_div,neg_sub]
  exact larger_difference p v.ne_zero hy hx hd (vu h)

theorem nonzero_of_error (p : AbsoluteValue k ℝ) {x a : k} {ε : ℝ} (e : ε < 1)
    (h : p (x/a-1) ≤ ε) : x ≠ 0 := by
  rintro rfl
  simp only [zero_div,zero_sub,map_neg_eq_map,map_one] at h
  exact e.not_ge h

theorem lifted_ratio (p : AbsoluteValue k ℝ)
    {x y u v f : k} (hd : δ ≤ 1/100)
    (hx : p (x/u-1) ≤ 3*δ) (hy : p (y/v-1) ≤ 3*δ)
    (lifted : p (f/(u/v)-1) ≤ δ) :
    p ((x/y)/f-1) ≤ 48*δ := by
  have h := ratio_relative_real p (show 3*δ ≤ 1/2 by linarith only [hd]) hx hy
  have pos := (p.nonneg _).trans lifted
  have g := relative_inverse p (show δ ≤ 1/2 by linarith only [hd]) lifted
  have u0 : u/v ≠ 0 := by
    intro hk
    rw [hk,div_zero,zero_sub,map_neg_eq_map,map_one] at lifted
    linarith
  rw [show (x/y)/f = ((x/y)/(u/v)) * (f/(u/v))⁻¹ by
    rw [inv_div, ← mul_div_assoc, div_mul_cancel₀ _ u0]]
  have z := times_close p h g (by linarith only [hd])
  linarith only [z,pos]

def separatedAt (rank : S → A → ℕ) (a b c : A) : Prop :=
  ∀ v, rank v a ≠ rank v b ∧ rank v a ≠ rank v c ∧ rank v b ≠ rank v c

theorem matched_of_relative [Nonempty S] {o : Offer kˣ J}
    (p : S → AbsoluteValue k ℝ) (rank : S → A → ℕ)
    (target : S → A → kˣ) (scale : S → kˣ)
    (ratio : A → A → A → kˣ) {q : ScalarLaw z e t} {μ : A → ℝ}
    (hd : δ ≤ 1/100)
    (coupling : Nonempty (Coupling q.p μ (fun a x =>
      ∀ v, p v ((scale v:k)*a.val / (target v x:k) - 1) ≤ δ) t))
    (sep : ∀ v x y, rank v x < rank v y →
      p v ((target v x:k)/(target v y:k)) ≤ δ)
    (lifted : ∀ x y v, separatedAt rank x y v → ∀ j : S,
      let g := fun r => leadValue (target j x:k) (target j r:k) (rank j x) (rank j r)
      p j ((ratio x y v:k)/(g y / g v)-1) ≤ δ)
    (tests : ∀ a b c : ↥q.support, ∀ x y v,
      ∀ u : kˣ, b.val-a.val = (c.val-a.val) * ((ratio x y v*u:kˣ):k) →
      (∀ j, p j ((u:k)-1) ≤ 48*δ) → u ∈ o.tests) :
    Matched o μ (separatedAt rank) ratio q := by
  refine ⟨_,coupling,?_⟩
  intro a b c x y v ga gb gc distinct
  let u (j : S) (r : A) := leadValue (target j x:k) (target j r:k) (rank j x) (rank j r)
  have good (b : ↥q.support) (y : A)
      (h : ∀ j, p j ((scale j:k)*b.val / (target j y:k) - 1) ≤ δ)
      (n : ∀ j, rank j x ≠ rank j y) (j : S) :
      p j ((scale j:k)*(b.val-a.val)/u j y - 1) ≤ 3*δ := by
    rw [mul_sub]
    exact leading_diff (p j) _ _ (n j) (ga j) (h j)
      (by linarith only [hd]) (sep j x y) (sep j y x)
  have X := good b y gb (fun j => (distinct j).1)
  have Y := good c v gc (fun j => (distinct j).2.1)
  obtain ⟨j⟩ := (inferInstance : Nonempty S)
  have nx := right_ne_zero_of_mul (nonzero_of_error (p j)
    (show 3*δ < 1 by linarith only [hd]) (X j))
  have ny := right_ne_zero_of_mul (nonzero_of_error (p j)
    (show 3*δ < 1 by linarith only [hd]) (Y j))
  let z := ratio x y v
  let m := Units.mk0 ((b.val-a.val)/(c.val-a.val)/(z:k))
    (div_ne_zero (div_ne_zero nx ny) z.ne_zero)
  have eq : b.val-a.val = (c.val-a.val)*((ratio x y v*m:kˣ):k) := by
    rw [Units.val_mul]
    change _ = _ * ((z:k) * ((b.val-a.val)/(c.val-a.val)/(z:k)))
    rw [mul_div_cancel₀ _ z.ne_zero,mul_div_cancel₀ _ ny]
  refine ⟨ny,m,tests a b c x y v m eq ?_,eq⟩
  intro i
  have le := lifted_ratio (p i) hd (X i) (Y i) (lifted x y v distinct i)
  rw [mul_div_mul_left _ _ (scale i).ne_zero] at le
  exact le

#print axioms matched_of_relative
end ConcreteF.TriEnergy.Tree
