import ResidualBox

/-!
# The simultaneous laws for all lists requested in one round

Two orders of conditioning are useful. For the energy comparison we
condition on the requested list and its exponent. For matching the
target draws we first condition on the target. The same exact
probability measure admits both descriptions.
-/
open MeasureTheory Set Metric
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual

theorem FiniteSamples.mixture {X Y I : Type} [Fintype I] [MeasurableSpace X]
    (w : Law I) {μ : I → Measure X} {r : X → Y}
    (h : ∀ i, FiniteSamples (μ i) r) : FiniteSamples (Residual.mixture w μ) r := by
  choose D full fin using h
  refine ⟨⋃ i, D i,ae_mixture _ fun i => ?_,?_⟩
  · exact (full i).mono fun _ hx => mem_iUnion.mpr ⟨i,hx⟩
  rw [Set.image_iUnion]
  exact Set.finite_iUnion fin

namespace Reservation
open Cyclic

structure Pool (A : Type) {P : Type} (K : P → Type) [∀ v, NormedField (K v)]
    {I : Type} (L : I → Type) (B : Type) [Fintype B] where
  N : ℕ
  sites : I → Set P
  genVal : ∀ i, L i → ∀ v, K v
  nz : ∀ i l v, genVal i l v ≠ 0
  dis : Pairwise (Function.onFun Disjoint sites)
  w : B → ℝ
  valid : IsLaw w
  base : B → Block A K
  rings : ∀ b i v, v ∈ sites i → (base b).RingAt v

namespace Pool
variable {A P I B : Type} {K : P → Type} [∀ v, NormedField (K v)] {L : I → Type}
    [Fintype B] (D : Pool A K L B)

def target : Law B := Law.pack D.w D.valid id

variable [∀ i, Fintype (L i)]

abbrev Exps (i : I) := Grid (L i) D.N

def frame (i : I) (n : D.Exps i) (b : B) :=
  (D.base b).inflated (D.sites i) (D.genVal i) (D.nz i) n

def carrierAt (b : B) : Set (Space A K) :=
  {x | ∃ (i : I) (n : D.Exps i), x ∈ (D.frame i n b).carrier}

def domain : Set (Space A K) := ⋃ b, D.carrierAt b

theorem domain_iff {x : Space A K} :
    x ∈ D.domain ↔ ∃ b i n, x ∈ (D.frame i n b).carrier :=
  mem_iUnion

theorem occupied [∀ v, IsUltrametricDist (K v)] {x : Space A K}
    (hx : x ∈ D.domain) : Occupied D.sites x := by
  obtain ⟨b,i,n,h⟩ := D.domain_iff.mp hx
  refine ⟨i,fun j ne => (D.frame i n b).ring_integral h ?_⟩
  intro v hv
  exact (D.base b).inflated_ring (D.nz i) n
    (fun hi => disjoint_left.mp (D.dis ne) hi hv) (D.rings b j v hv)

theorem frame_ring {U : Set P} (active : ∀ i, D.sites i ⊆ U)
    (outside : ∀ b v, v ∉ U → (D.base b).RingAt v)
    (i : I) (n : D.Exps i) (b : B) (v : P) (h : v ∉ U) :
    (D.frame i n b).RingAt v :=
  (D.base b).inflated_ring (D.nz i) n (fun hv => h (active i hv)) (outside b v h)

theorem integral_off [∀ v, IsUltrametricDist (K v)] {U : Set P}
    (active : ∀ i, D.sites i ⊆ U) (outside : ∀ b v, v ∉ U → (D.base b).RingAt v)
    {x : Space A K} (hx : x ∈ D.domain) : Integral Uᶜ x := by
  obtain ⟨b,i,n,h⟩ := D.domain_iff.mp hx
  exact (D.frame i n b).ring_integral h (D.frame_ring active outside i n b)

variable [Fintype A] [Fintype P] [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)]
    [∀ v, BorelSpace (K v)]

def rootLaw := mixture D.target (fun b => (D.base b).law)
instance rootLaw_probability : IsProbabilityMeasure D.rootLaw := by
  unfold rootLaw
  infer_instance

def part (i : I) := reservedLaw (D.sites i) (D.genVal i) D.N D.rootLaw
instance part_probability (i : I) : IsProbabilityMeasure (D.part i) := by
  unfold part
  infer_instance

theorem part_eq (i : I) :
    D.part i = mixture (Law.uniform (D.Exps i))
      (fun n => mixture D.target fun b => (D.frame i n b).law) := by
  unfold part reservedLaw orbitLaw
  congr 1
  funext n
  unfold slice rootLaw
  rw [map_mixture _ _ (by fun_prop)]
  congr 1
  funext b
  exact (D.base b).inflated_law (D.nz i) n

theorem part_shift (i : I) (p : Space A K) :
    shiftBy (D.part i) p = mixture (Law.uniform (D.Exps i))
      (fun n => mixture D.target fun b => ((D.frame i n b).moved p).law) := by
  rw [D.part_eq,shiftBy_mixture]
  simp only [shiftBy_mixture,Block.moved_law]

theorem part_finite {Y : Type} {r : Space A K → Y} (i : I) (p : Space A K)
    (fin : ∀ E, IsCompact E → (r '' E).Finite) :
    FiniteSamples (shiftBy (D.part i) p) r := by
  rw [D.part_shift]
  exact FiniteSamples.mixture _ fun _ => FiniteSamples.mixture _ fun _ => Block.finite _ fin

omit [∀ i, Fintype (L i)] in
theorem inv [∀ v, IsUltrametricDist (K v)] (i : I) : Inv (D.sites i) D.rootLaw :=
  Inv.mixture _ fun b => (D.base b).integral_inv (D.rings b i)

variable [Fintype I] [Nonempty I]

def conditional (b : B) := mixture (Law.uniform I)
  (fun i => mixture (Law.uniform (D.Exps i)) (fun n => (D.frame i n b).law))

instance conditional_probability (b : B) : IsProbabilityMeasure (D.conditional b) := by
  unfold conditional
  infer_instance

def sample := mixture (Law.uniform I) D.part
instance sample_probability : IsProbabilityMeasure D.sample := by
  unfold sample
  infer_instance

theorem sample_eq : D.sample = mixture D.target D.conditional := by
  unfold sample conditional
  rw [mixture_comm D.target (Law.uniform I)]
  congr 1
  funext i
  rw [D.part_eq,mixture_comm (Law.uniform (D.Exps i)) D.target]

theorem conditional_supported (b : B) :
    ∀ᵐ x ∂D.conditional b, x ∈ D.carrierAt b :=
  ae_mixture _ fun i => ae_mixture _ fun n =>
    (D.frame i n b).supported.mono fun _ hx => ⟨i,n,hx⟩

theorem full : ∀ᵐ x ∂D.sample, x ∈ D.domain := by
  rw [D.sample_eq]
  exact ae_mixture _ fun b =>
    (D.conditional_supported b).mono fun _ hx => mem_iUnion.mpr ⟨b,hx⟩

theorem atoms {Y : Type} {r : Space A K → Y} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (v : A) (j : Y → ℂ) (near : ∀ b x, ‖x.1 v - j (r x)‖ ≤ t*(D.base b).R v)
    (y : Y) : D.sample.real {x | r x = y} ≤ t := by
  rw [D.sample_eq]
  refine mixture_mass_le _ _ fun b => mixture_mass_le _ _ fun i => mixture_mass_le _ _ fun n => ?_
  let F := D.frame i n b
  exact boxLaw_mass F.c F.R F.d F.S F.hS F.hR h0 h1 v j (near b) y

theorem pairing {k J : Type} [Field k] {z : k} {e : ℕ} {t : ℝ}
    {q : ScalarLaw z e t} {r : Space A K → k} (hr : Fibers r) (ht : 0 ≤ t)
    (rep : Atomic D.sample r (scalar q))
    (o : Offer kˣ J) (clean : B → B → B → Prop) (ratio : B → B → B → kˣ)
    (enter : ∀ a b c x y u, x ∈ D.carrierAt a → y ∈ D.carrierAt b →
      u ∈ D.carrierAt c → clean a b c → r u-r x ≠ 0 ∧
        ∃ s ∈ o.tests, r y-r x = (r u-r x) * ((ratio a b c * s : kˣ) : k)) :
    Matched o D.w clean ratio q := by
  rw [D.sample_eq] at rep
  apply rep.matched D.valid hr ht (fun y b => ∃ x ∈ D.carrierAt b, r x = y) _ o clean ratio
  · rintro _ _ _ a b c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨u,hu,rfl⟩
    exact enter a b c x y u hx hy hu
  exact fun b => (D.conditional_supported b).mono fun x hx => ⟨x,hx,rfl⟩

#print axioms sample_eq
#print axioms atoms
#print axioms pairing
end Pool
end Reservation
end ConcreteF.TriEnergy.Residual
