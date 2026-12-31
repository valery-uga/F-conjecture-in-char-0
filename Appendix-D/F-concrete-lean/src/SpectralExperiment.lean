import SpectralWordDepth

/-!
# The scalar experiment on a finite list of rational-section tests

Only the multiplier produced by a nondegenerate ratio is requested.
Its arithmetic depth follows from the bounds for the lifted generators
and the scalar-law support. Coincident draws place no extra requirements
on the test list.
-/

open scoped Classical BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed ConcreteF.CRT
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {S : Places} {A B J U : Type*} [Fintype A] [Fintype B] [Fintype U]
    {t δ : ℝ} {e d h N n j M m : ℕ} {L : ℕ → ℕ}
    {o : Offer Groundˣ J}

def testsAt (o : Offer Groundˣ J) (S : Places) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ u : Groundˣ, Budget omegaK m u →
    (∀ v : ↥S, placeNorm v.val ((u:Ground)-1) ≤ 48*δ) → u ∈ o.tests

theorem matched_finite [Nonempty ↥S]
    (rank : ↥S → A → ℕ)
    (target : ↥S → A → Groundˣ) (scale : ↥S → Groundˣ)
    (ratio : A → A → A → Groundˣ) {q : ScalarLaw omegaK e t} {μ : A → ℝ}
    (hd : δ ≤ 1/100)
    (coupling : Nonempty (Coupling q.p μ (fun a x =>
      ∀ v : ↥S, placeNorm v.val ((scale v:Ground)*a.val / (target v x:Ground) - 1) ≤ δ) t))
    (sep : ∀ v x y, rank v x < rank v y →
      placeNorm v.val ((target v x:Ground)/(target v y:Ground)) ≤ δ)
    (lifted : ∀ x y v, separatedAt rank x y v → ∀ j : ↥S,
      let g := fun r => leadValue (target j x:Ground) (target j r:Ground) (rank j x) (rank j r)
      placeNorm j.val ((ratio x y v:Ground)/(g y / g v)-1) ≤ δ)
    (depth : ∀ x y v, Budget omegaK m (ratio x y v))
    (tests : testsAt o S (max (e+2) m + 1) δ) :
    Matched o μ (separatedAt rank) ratio q := by
  refine ⟨_,coupling,?_⟩
  intro a b c x y v ga gb gc distinct
  let u (j : ↥S) (r : A) :=
    leadValue (target j x:Ground) (target j r:Ground) (rank j x) (rank j r)
  have good (b : ↥q.support) (y : A)
      (h : ∀ j, placeNorm j.val ((scale j:Ground)*b.val / (target j y:Ground) - 1) ≤ δ)
      (n : ∀ j, rank j x ≠ rank j y) (j : ↥S) :
      placeNorm j.val ((scale j:Ground)*(b.val-a.val)/u j y - 1) ≤ 3*δ := by
    rw [mul_sub]
    exact leading_diff (placeNorm j.val) _ _ (n j) (ga j) (h j)
      (by linarith only [hd]) (sep j x y) (sep j y x)
  have X := good b y gb (fun j => (distinct j).1)
  have Y := good c v gc (fun j => (distinct j).2.1)
  obtain ⟨j⟩ := (inferInstance : Nonempty ↥S)
  have nx := right_ne_zero_of_mul (nonzero_of_error (placeNorm j.val)
    (show 3*δ < 1 by linarith only [hd]) (X j))
  have ny := right_ne_zero_of_mul (nonzero_of_error (placeNorm j.val)
    (show 3*δ < 1 by linarith only [hd]) (Y j))
  let z := ratio x y v
  let a' := Units.mk0 ((b.val-a.val)/(c.val-a.val)/(z:Ground))
    (div_ne_zero (div_ne_zero nx ny) z.ne_zero)
  have eq : b.val-a.val = (c.val-a.val)*((ratio x y v*a':Groundˣ):Ground) := by
    rw [Units.val_mul]
    change _ = _ * ((z:Ground) * ((b.val-a.val)/(c.val-a.val)/(z:Ground)))
    rw [mul_div_cancel₀ _ z.ne_zero,mul_div_cancel₀ _ ny]
  have mem : Budget omegaK (max (e+2) m + 1) a' := by
    rw [Budget,show a'.val = _ from rfl]
    change RatFunc.C ((b.val-a.val)/(c.val-a.val)/(z:Ground)) ∈ _
    rw [map_div₀,map_div₀,map_sub,map_sub]
    exact opSet_div (opSet_mono _ (le_max_left _ _)
      (opSet_div (opSet_sub (q.small b) (q.small a)) (opSet_sub (q.small c) (q.small a))))
      (opSet_mono _ (le_max_right _ _) (depth x y v))
  refine ⟨ny,a',tests a' mem ?_,eq⟩
  intro i
  have le := lifted_ratio (placeNorm i.val) hd (X i) (Y i) (lifted x y v distinct i)
  rw [mul_div_mul_left _ _ (scale i).ne_zero] at le
  exact le

variable (rank : ↥S → B → Fin (3*N)) (g : ↥S → U → Groundˣ) (sign r : ↥S → U)

omit [Fintype B] in
theorem rank_separation
    (hd : primeP ≤ d)
    (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (hr : ∀ v, 2 ≤ placeNorm v.val (g v (r v)).val)
    (hn : 0 < n)
    (hM : n + 2*(radiusCost U (scalarBound (d+1)) * ∑ i ∈ Finset.range j, L i) ≤ M)
    (v : ↥S) (a b : Targets B (↥S) (Amp U L j))
    (lt : wordRank rank v a < wordRank rank v b) :
    placeNorm v.val ((wordTarget rank g r M v a).val / (wordTarget rank g r M v b).val) ≤
      (n:ℝ)⁻¹ :=
  levels_apart (size_ampWord (g v) L (fun t => size_of_depth v.val hd (hg v t)) j _)
    (size_ampWord (g v) L (fun t => size_of_depth v.val hd (hg v t)) j _)
    (hr v) hM hn lt

theorem matched_words [Nonempty ↥S]
    (hd : primeP ≤ d)
    (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (hs : ∀ v, g v (sign v) = -1)
    (hr : ∀ v, 2 ≤ placeNorm v.val (g v (r v)).val)
    (hn : 100 ≤ n)
    (hM : n + 2*(radiusCost U (scalarBound (d+1)) * ∑ i ∈ Finset.range j, L i) ≤ M)
    {φ : ↥S → Groundˣ → Groundˣ} (l : Lifts S d h m φ)
    (precision : leadNeed S U L j M N n ≤ h)
    {q : ScalarLaw omegaK e t} {μ : Targets B (↥S) (Amp U L j) → ℝ}
    (scale : ↥S → Groundˣ)
    (coupling : Nonempty (Coupling q.p μ (fun a x =>
      ∀ v : ↥S, placeNorm v.val ((scale v:Ground)*a.val / (wordTarget rank g r M v x).val - 1) ≤
        (n:ℝ)⁻¹) t))
    (tests : testsAt o S (max (e+2) (leadDepth (↥S) U L j M N m) + 1) (n:ℝ)⁻¹) :
    Matched o μ (fun a b c => separated rank a.1 b.1 c.1)
      (lead rank (fun u => ampWord (liftedGen φ g u) L j)
        (fun u => liftedGen φ g u (sign u)) (fun u => liftedGen φ g u (r u)) M) q := by
  have n0 : 0 < n := by omega
  have ne : (n:ℝ)⁻¹ ≤ 1/100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  have eq :
      (fun a b c : Targets B (↥S) (Amp U L j) => separated rank a.1 b.1 c.1) =
      separatedAt (wordRank rank) := by
    funext a b c
    simp only [separated,separatedAt,wordRank,ne_eq,Fin.val_inj]
  rw [eq]
  exact matched_finite (wordRank rank) (wordTarget rank g r M) scale _ ne coupling
    (rank_separation rank g r hd hg hr n0 hM)
    (signed_approx rank g sign r M l hg hs n0 precision)
    (lead_depth rank (liftedGen φ g) sign r L j M (fun v u => l.small _ _ (hg v u)))
    tests

#print axioms matched_finite
#print axioms rank_separation
#print axioms matched_words

end ConcreteF.TriEnergy.Spectral
