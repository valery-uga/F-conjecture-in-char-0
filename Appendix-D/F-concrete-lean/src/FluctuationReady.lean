import FluctuationProfile
import FluctuationRows

/-!
# Instantiating the fluctuation test on finite perturbed quartets

The digit law is uniform and independent of the underlying coloring.
The readings, the perturbation directions and the physical offsets may
depend on the chart of the coloring. In particular the scalar profile
hypothesis is needed only for each fixed realization of the digits.
-/

open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Function Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B I J K : Type*} [Field K] [Fintype B] [Fintype I] [Fintype J]
  {N : ℕ}

abbrev Draw (I J : Type*) (N : ℕ) := I → Digit I (Triple J) N

def column (μ : B → ℝ) (N : ℕ)
    (r : B → I → K) (u : B → J → K) (t : J → ℝ)
    (X : Reading I B K) (P : Profile I B) (f : Triple K → K) (ε : ℝ) : Prop :=
  (∀ i c b, P i c b ∈ Set.Icc 0 1) ∧
  ∀ i c (s : Draw I J N), wgt μ (fun b =>
    (mass t (fun d =>
      X i b (f (trip r (digits r (independent u)) i b s) + u b d) = c) - P i c b)^2) ≤ ε^2

def triLaw (B I J : Type*) [Fintype I] [Fintype J] (N : ℕ) :
    ScalarLaws B (fun _ : I => Digit I (Triple J) N) := fun _ _ => uni _

omit [Fintype B] in
theorem tri_law (hN : 0 < N) (b : B) (i : I) : IsLaw (triLaw B I J N b i) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact uni_law _

omit [Fintype B] in
theorem tri_test (hN : 0 < N) (r : B → I → K) (e : B → J → K)
    (hr : ∀ b i, r b i ≠ 0) (ir : ∀ b, Injective (r b)) (b : B)
    {i j k l : I} (h : Apart i j k l) (d : Triple J) :
    ShiftTest (triLaw B I J N) r (digits r (independent e)) b i j k l (independent e b d) (N:ℝ)⁻¹ := by
  let c := fun n => requests (r b) (independent e b) n (i,j,k,l,d)
  have hc (n : I) := digit_near hN (requests (r b) (independent e b) n) (i,j,k,l,d)
  refine ⟨c j,c k,c l,?_,hc j,hc k,hc l⟩
  simp only [c,requests,if_true,if_neg (Ne.symm h.jk),if_neg (Ne.symm h.jl),
    if_neg (Ne.symm h.kl)]
  exact explicit_lifts _ _ _ _ (hr b i) (hr b j) (hr b k) (hr b l)
    ((ir b).ne h.ji) ((ir b).ne h.ki) ((ir b).ne h.li)
    ((ir b).ne h.jk) ((ir b).ne h.jl) ((ir b).ne h.kl) _

theorem column_bits (μ : B → ℝ) (hN : 0 < N)
    (r : B → I → K) (u : B → J → K) (t : J → ℝ)
    {X : Reading I B K} {P : Profile I B} {f : Triple K → K} {ε : ℝ}
    (h : column μ N r u t X P f ε) :
    Bits (triLaw B I J N) μ r (digits r (independent u)) t u X P f ε := by
  refine ⟨h.1,fun i c => ?_⟩
  let L : (i : I) → Digit I (Triple J) N → ℝ := fun _ => uni _
  let p (s : Draw I J N) := ∏ i, L i (s i)
  have hp : IsLaw p := by
    constructor
    · exact fun s => prod_nonneg (fun i _ => (tri_law (J := J) hN () i).nn _)
    · have e := Fintype.prod_sum (κ := fun _ : I => Digit I (Triple J) N) L
      exact e.symm.trans (prod_eq_one fun i _ => (tri_law (J := J) hN () i).total)
  let F := empirical r (digits r (independent u) (N := N)) t u X f i c
  change wgt μ (fun b => wgt p (fun s => (F b s-P i c b)^2)) ≤ ε^2
  rw [TriEnergy.swap]
  exact hp.le (h.2 i c)

def hits (r : B → I → K) (u : B → J → K) (X Y Z : Reading I B K) (N : ℕ) :=
  hit r (digits r (independent u) (N := N)) X Y Z

set_option maxHeartbeats 600000 in
theorem sampled_ready (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    (hN : 0 < N) (t : J → ℝ) (ht : IsLaw t) (u : B → J → K)
    (r : B → I → K) (hr : ∀ b i, r b i ≠ 0) (ir : ∀ b, Injective (r b))
    {X Y Z : Reading I B K} {P Q U : Profile I B} {ε : ℝ} (he : 0 ≤ ε)
    (hx : column μ N r u t X P Prod.fst ε)
    (hy : column μ N r u t Y Q (fun z => z.2.1) ε)
    (hz : column μ N r u t Z U (fun z => z.2.2) ε) :
    Ready (triLaw B I J N) μ (3*(N:ℝ)⁻¹+3*ε)
      (hits r u X Y Z N) (predict P Q U) := by
  exact ready _ μ (tri_law hN) hμ sub r _ t u hr ht (by positivity) he
    (fun b i j k l h d => tri_test hN r u hr ir b h d)
    (column_bits μ hN r u t hx) (column_bits μ hN r u t hy) (column_bits μ hN r u t hz)

def matrixRead (z : B → Quartet K) (r : B → I → K) (χ : B → RatFunc K → Fin 4)
    (f : Triple (RatFunc K) → RatFunc K) : Reading I B K :=
  fun i b t => χ b (f ((z b).row (r b i)) + RatFunc.C t*(z b).h)

def matrixHits (z : B → Quartet K) (r : B → I → K) (χ : B → RatFunc K → Fin 4)
    (u : B → J → K) (N : ℕ) :=
  hits r u (matrixRead z r χ Prod.fst) (matrixRead z r χ (fun y => y.2.1))
    (matrixRead z r χ (fun y => y.2.2)) N

def delta (r : B → I → K) (u : B → J → K) (b : B) (s : Draw I J N) : Quad K :=
  offset (r b) (fun i => digits r (independent u) b i (s i))

omit [Fintype B] in
theorem matrix_readout (z : B → Quartet K) (r : B → I → K) (χ : B → RatFunc K → Fin 4)
    (u : B → J → K) (p : Fin 4) (i : I) (b : B) (s : Draw I J N) :
    matrixHits z r χ u N p i b s = flag (matchesRow (χ b) p
      (((z b).perturb (delta r u b s)).row (r b i))) := by
  rw [Quartet.row_perturb]
  rfl

omit [Fintype B] in
theorem matrix_missing (μ : B → ℝ) (G : B → Prop)
    (z : B → Quartet K) (r : B → I → K) (χ : B → RatFunc K → Fin 4)
    (u : B → J → K) (hr : ∀ b i, r b i ≠ 0)
    (T : B → Finset (RatFunc K))
    (hq : ∀ b, 0 < μ b → G b → QuartetsOn (T b) (χ b))
    (hm : ∀ b, 0 < μ b → G b → ∀ s : Draw I J N,
      ((z b).perturb (delta r u b s)).m ≠ 0)
    (hc : ∀ b, 0 < μ b → G b → ∀ s : Draw I J N,
      ((z b).perturb (delta r u b s)).covered (T b) (r b)) :
    Absent μ G (matrixHits z r χ u N) := by
  intro b hb hg s
  obtain ⟨p,hp⟩ := Quartet.missing _ (r b) (hr b) (hm b hb hg s) (hc b hb hg s)
    (χ b) (hq b hb hg)
  exact ⟨p,fun i => (matrix_readout _ _ _ _ _ _ _ _).trans (flag_false (hp i))⟩

#print axioms sampled_ready
#print axioms matrix_missing
end ConcreteF.Fluct
