import Marks
import Prime
import PrescribedRoot
import Radius

/-!
# The explicit family and its map to the moduli scheme

The geometric hypotheses are exactly those used for the earlier theorem.
No separation or nonmembership hypothesis is needed to form the family,
prove its cardinality or prove that the class has multiplicity one.
-/

open scoped Classical Polynomial
open CategoryTheory AlgebraicGeometry
open RationalSections RationalSections.LabelHeight RationalSections.Configuration
open ZeroMain
noncomputable section
namespace ConcreteF

universe u
variable {K : Type*} [Field K] {L : Type u} [Field L]

theorem map_mark (σ : K →+* L) (w : K) (D m : ℕ) (a : Mat D m) :
    mapRatFunc σ (mark w D m a) = mark (σ w) D m a := by
  unfold mark
  rw [mapRatFunc_liftP]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_intCast, map_sum, map_mul, map_pow, map_intCast]

theorem marks_initial (w : K) {D m : ℕ} (hD : 0 < D) (hm : 1 ≤ m) :
    ∃ i j l : Mat D m, mark w D m i = 0 ∧ mark w D m j = 1 ∧
      mark w D m l = RatFunc.X := by
  have a := powerBox_initial w hD hm
  obtain ⟨i,hi⟩ := mem_powerBox.mp (a (show (0 : RatFunc K) ∈ {0,1,RatFunc.X} by simp))
  obtain ⟨j,hj⟩ := mem_powerBox.mp (a (show (1 : RatFunc K) ∈ {0,1,RatFunc.X} by simp))
  obtain ⟨l,hl⟩ := mem_powerBox.mp (a (show (RatFunc.X : RatFunc K) ∈ {0,1,RatFunc.X} by simp))
  exact ⟨i,j,l,hi,hj,hl⟩

theorem immersion [Infinite L] {D m : ℕ} (hD : 0 < D) (hm : 1 ≤ m)
    (w : L) (M : Space L (Mat D m)) (G : M.StandardFacts)
    (f : M.Curve) (hf : M.Realizes (mark w D m) f) :
    ∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val := by
  obtain ⟨i,j,l,hi,hj,hl⟩ := marks_initial w hD hm
  exact hf.section_of_normalized G.four hi hj hl

theorem positive_dim {p : ℕ} (hp : p.Prime) : 0 < 2*(p-1) :=
  Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp.one_lt)

theorem box_defined [IsAlgClosed L] [CharZero L] {p : ℕ}
    (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*p)) {m : ℕ} (hm : 1 ≤ m)
    (M : Space L (Mat (2*(p-1)) m)) (G : M.StandardFacts) :
    Function.Injective (mark ξ (2*(p-1)) m) ∧
    (∃! f : M.Curve, M.Realizes (mark ξ (2*(p-1)) m) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ (2*(p-1)) m) f →
      ∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val := by
  obtain ⟨σ,e,_⟩ := embedding_at_root (Nat.mul_pos (by decide) hp.pos) hw hξ
  have eq : mapRatFunc σ.toRingHom ∘ mark w (2*(p-1)) m = mark ξ (2*(p-1)) m := by
    rw [← e]
    exact funext fun i => map_mark σ.toRingHom _ _ _ i
  have inj := (mapRatFunc σ.toRingHom).injective.comp (mark_injective hp large hw m)
  rw [eq] at inj
  obtain ⟨f,hf⟩ := G.extend _ inj
  exact ⟨inj, ⟨f,hf,fun _ hg => hg.unique hf⟩, immersion (positive_dim hp) hm ξ M G⟩

/-- Dimension of the power basis and the actual number of marks (including ∞). -/
def dimD : ℕ := 2 * (primeP - 1)
def markTotal (D m : ℕ) := (2*m+1) ^ (D*(m+1)) + 1
def marksN : ℕ := markTotal dimD radius
abbrev Ground := OneField.field primeP
abbrev Labels := Mat dimD radius

theorem count_formula (D m : ℕ) : Fintype.card (Option (Mat D m)) = markTotal D m :=
  mark_count D m

theorem fixed_count : Fintype.card (Option Labels) = marksN :=
  count_formula dimD radius

/-- Specifying w in the source rather than quantifying over an unspecified
embedding makes the remaining finite numerical assertion closed. -/
private theorem order_pos : 0 < 3 * primeP := Nat.mul_pos (by decide) primeP_prime.pos

private local instance n_nezero : NeZero (3 * primeP) := ⟨order_pos.ne'⟩
private local instance n_rat : NeZero ((3 * primeP : ℕ) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr order_pos.ne'⟩
private local instance cext : IsCyclotomicExtension {3 * primeP} ℚ Ground :=
  CyclotomicField.isCyclotomicExtension (3 * primeP) ℚ

def omegaK : Ground := IsCyclotomicExtension.zeta (3*primeP) ℚ Ground
theorem omegaK_primitive : IsPrimitiveRoot omegaK (3*primeP) :=
  IsCyclotomicExtension.zeta_spec _ _ _

def fixedLabels : Finset (RatFunc Ground) :=
  powerBox omegaK dimD radius

theorem total_card {p : ℕ} (hp : p.Prime) (large : 2^816 < p)
    {w : OneField.field p} (hw : IsPrimitiveRoot w (3*p)) (m : ℕ) :
    (powerBox w (2*(p-1)) m).card + 1 = markTotal (2*(p-1)) m :=
  congrArg Nat.succ (powerBox_card hp large hw m)

theorem fixedLabels_card : fixedLabels.card + 1 = marksN :=
  total_card primeP_prime primeP_large omegaK_primitive radius

theorem fixedLabels_initial : {0,1,RatFunc.X} ⊆ fixedLabels :=
  powerBox_initial _ (positive_dim primeP_prime) size_at_least_one

theorem fixed_family [IsAlgClosed L] [CharZero L] {ξ : L}
    (hξ : IsPrimitiveRoot ξ (3*primeP)) (M : Space L Labels) (G : M.StandardFacts) :
    Function.Injective (mark ξ dimD radius) ∧
    (∃! f : M.Curve, M.Realizes (mark ξ dimD radius) f) ∧
    ∀ f : M.Curve, M.Realizes (mark ξ dimD radius) f →
      ∃ π : M.X ⟶ P1 L, f.val ≫ π = 𝟙 _ ∧ IsClosedImmersion f.val :=
  box_defined primeP_prime primeP_large omegaK_primitive hξ size_at_least_one M G

#print axioms fixed_count
#print axioms fixedLabels_initial
#print axioms fixedLabels_card
#print axioms fixed_family

end ConcreteF
