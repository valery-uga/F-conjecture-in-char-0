import FluctuationReady
import FluctuationHigh
import FluctuationDepth

/-!
# The exceptional row estimate in Note H

The inputs are the observed profiles, their scalar drift bounds and
the quartet tests on the listed finite set. All scalar translations
in the proof are produced by the displayed finite digit construction.
-/
open scoped BigOperators Classical
open ConcreteF.Final ConcreteF.TriEnergy
open RationalSections.FourShifts
open Function Finset
noncomputable section
namespace ConcreteF.Fluct

variable {B I J K : Type*} [Field K] [Fintype B] [Fintype I] [Fintype J]

private theorem rows_at
    (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
    {N : ℕ} (hN : 0 < N) (u : J → K) (q : J → ℝ) (hq : IsLaw q)
    (r : I → K) (hr : ∀ i, r i ≠ 0) (ir : Injective r) (hm : 4 ≤ Fintype.card I)
    (o h v : RatFunc K) (hv : ∀ c : K, v ≠ RatFunc.C c * h)
    (χ : B → RatFunc K → Fin 4) (p : K → Fin 4 → B → ℝ)
    (hp : ∀ y c b, p y c b ∈ Set.Icc (0:ℝ) 1)
    (U : Finset (RatFunc K)) (quartet : ∀ b, 0 < μ b → QuartetsOn U (χ b))
    (covered : ∀ b : B, ∀ s : Draw I J N,
      ((rowQuartet o h v).perturb (delta (fun _ => r) (fun _ => u) b s)).covered U r)
    {ε a T : ℝ} (he : 0 ≤ ε) (ha : 0 < a) (hT : 0 < T)
    (drift : ∀ (s : Draw I J N) i (c : Fin 4),
      let t := fun b : B => trip (fun _ => r) (digits (fun _ => r)
        (independent (fun _ => u))) i b s
      let P := fun y (f : Triple K → K) => wgt μ (fun b =>
        (mass q (fun d => χ b (o + RatFunc.C y*v + RatFunc.C (f (t b)+u d)*h) = c)
          - p y c b)^2)
      P 0 Prod.fst ≤ ε^2 ∧ P 0 (fun z => z.2.1) ≤ ε^2 ∧ P (r i) (fun z => z.2.2) ≤ ε^2)
    (G : B → Prop) (i₀ : I)
    (good : ∀ b, G b → GoodRows r p a T b i₀) :
    let e := 3*(N:ℝ)⁻¹ + 3*ε
    a^3 * mass μ G ≤ e + 3 * ((3*T + 3*Fintype.card I*e +
      (Fintype.card I:ℝ)^5*e^2)/(a^2*T)^2) := by
  let R := fun _ : B => r
  let E := fun _ : B => u
  let Z := fun _ : B => rowQuartet o h v
  let X₁ := matrixRead Z R χ Prod.fst
  let X₂ := matrixRead Z R χ (fun z => z.2.1)
  let X₃ := matrixRead Z R χ (fun z => z.2.2)
  have a₁ : column μ N R E q X₁ (zeroProfile I p) Prod.fst ε := by
    refine ⟨fun _ => hp 0,fun i c s => ?_⟩
    have g := (drift s i c).1
    simpa only [X₁,matrixRead,Z,rowQuartet,Quartet.row,first,map_zero,mul_zero,add_zero,
      zero_mul,zeroProfile] using g
  have a₂ : column μ N R E q X₂ (zeroProfile I p) (fun z => z.2.1) ε := by
    refine ⟨fun _ => hp 0,fun i c s => ?_⟩
    have g := (drift s i c).2.1
    simpa only [X₂,matrixRead,Z,rowQuartet,Quartet.row,second,map_zero,mul_zero,add_zero,
      zero_mul,zero_div,zeroProfile] using g
  have a₃ : column μ N R E q X₃ (rowProfile r p) (fun z => z.2.2) ε := by
    refine ⟨fun i => hp (r i),fun i c s => ?_⟩
    have g := (drift s i c).2.2
    simpa only [X₃,matrixRead,Z,rowQuartet,Quartet.row,third,map_zero,mul_zero,add_zero,
      zero_mul,zero_div,rowProfile] using g
  have rd := sampled_ready μ hμ sub hN q hq E R (fun _ => hr) (fun _ => ir) he a₁ a₂ a₃
  have miss := matrix_missing μ G Z R χ E (fun _ => hr) (fun _ => U)
    (fun b hb _ => quartet b hb) (N := N) (fun _ _ _ _ => row_m_nonzero o h v hv _) (fun b _ _ => covered b)
  exact rows_cost _ μ (tri_law hN) hμ sub (by positivity) hm r p hp rd G i₀ miss ha hT good

def RowDrift (μ : B → ℝ) (N : ℕ) (D : Finset K) (q : ↥D → ℝ)
    (r : I → K) (o h v : RatFunc K) (χ : B → RatFunc K → Fin 4)
    (p : K → Fin 4 → B → ℝ) (ε : ℝ) :=
  ∀ (s : RowSample I D N) i (c : Fin 4),
    let t := rowPerturb r D s i
    let P := fun (y u : K) => wgt μ (fun b =>
      (mass q (fun d => χ b (o + RatFunc.C y*v + RatFunc.C (u+d.val)*h) = c)
        - p y c b)^2)
    P 0 t.1 ≤ ε^2 ∧ P 0 t.2.1 ≤ ε^2 ∧ P (r i) t.2.2 ≤ ε^2

theorem rows_bound
  (μ : B → ℝ) (hμ : ∀ b, 0 ≤ μ b) (sub : ∑ b, μ b ≤ 1)
  {N : ℕ} (hN : 0 < N) (D : Finset K) (q : ↥D → ℝ) (hq : IsLaw q)
  (r : I → K) (hr : ∀ i, r i ≠ 0) (ir : Function.Injective r) (hm : 4 ≤ Fintype.card I)
  (o h v : RatFunc K) (hv : ∀ c : K, v ≠ RatFunc.C c * h)
  (χ : B → RatFunc K → Fin 4) (p : K → Fin 4 → B → ℝ)
  (hp : ∀ y c b, p y c b ∈ Set.Icc (0:ℝ) 1)
  (U : Finset (RatFunc K)) (quartet : ∀ b, 0 < μ b → QuartetsOn U (χ b))
  (covered : ∀ s : RowSample I D N,
    ((rowQuartet o h v).perturb (rowDelta r D s)).covered U r)
  {ε a T : ℝ} (he : 0 ≤ ε) (ha : 0 < a) (hT : 0 < T)
  (drift : RowDrift μ N D q r o h v χ p ε)
  (G : B → Prop) (i₀ : I)
  (good : ∀ b, G b → a ≤ p 0 0 b ∧ a ≤ p 0 1 b ∧ a ≤ p 0 2 b ∧
    a ≤ p (r i₀) 0 b ∧ T ≤ ∑ i, p (r i) 3 b) :
  let e := 3*(N:ℝ)⁻¹ + 3*ε
  a^3 * mass μ G ≤ e + 3 * ((3*T + 3*Fintype.card I*e +
    (Fintype.card I:ℝ)^5*e^2)/(a^2*T)^2) := by
  exact rows_at μ hμ sub hN (fun x : ↥D => x.val) q hq r hr ir hm o h v hv χ p hp
    U quartet (fun _ => covered) he ha hT drift G i₀ good

#print axioms rows_bound
end ConcreteF.Fluct
