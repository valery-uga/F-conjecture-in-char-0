import SpectralOutput
import SignedCutSpectral

/-!
# The finite list of auxiliary products and the drift hypotheses

Each choice of one test per singleton and each choice of a single cut
is included before any minimizer or averaging weight is known. All subset
products of the corresponding quotients belong to the auxiliary list.
-/

open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {k G S J A H : Type*} [Field k] [CommGroup G] [Fintype S] [Fintype A]

def liftNeeded (Y : Cut S → Finset G) (φ : S → G → G) (v : S) : Finset G :=
  Finset.univ.biUnion (fun C => (insert 1 (Y C)).image (φ v))

def products [Fintype H] (Y : Cut S → Finset G) (φ : S → G → G)
    (C : H → Cut S) : Finset G :=
  let U := (j : H) → ↥(insert 1 (Y (C j)))
  (Finset.univ : Finset U).biUnion (fun r => Finset.univ.image (fun m : Cut H =>
    maskProd (fun j => auxiliary (r j).val (C j) (fun v => φ v (r j).val)) m))

def requested (Y : Cut S → Finset G) (φ : S → G → G) : Finset G :=
  products Y φ alone ∪ Finset.univ.biUnion (fun C => products Y φ (fun _ : Unit => C))

theorem mem_liftNeeded {Y : Cut S → Finset G} (φ : S → G → G) {C : Cut S}
    (v : S) {a : G} (ha : a ∈ insert 1 (Y C)) : φ v a ∈ liftNeeded Y φ v :=
  Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,Finset.mem_image_of_mem _ ha⟩

theorem mem_products [Fintype H] (Y : Cut S → Finset G) (φ : S → G → G)
    (C : H → Cut S) (a : H → G) (ha : ∀ j, a j ∈ insert 1 (Y (C j))) (m : Cut H) :
    maskProd (fun j => auxiliary (a j) (C j) (fun v => φ v (a j))) m ∈ products Y φ C :=
  Finset.mem_biUnion.mpr ⟨fun j => ⟨a j,ha j⟩,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩⟩

variable {T : Table k} {o : Offer kˣ J} {t : ℝ}
    {q : S → A → ℝ} {x : S → A → kˣ}

local instance (priority := 2000) unitsDecEq : DecidableEq kˣ :=
  fun a b => Classical.propDecidable (a = b)

theorem pair_drift (a : PairMinima T o t) (ht : 0 ≤ t)
    (i : Fin 2) (r : kˣ) (hr : r ∈ o.tests) :
    rootNorm T (shift T (action (pairM k) (pairC k) i r) (a.b i) - a.b i) ≤ 3*t := by
  let D := action (pairM k) (pairC k)
  let v := move T D r a.b - a.b
  have bound : familySq T pairWeight v ≤ (2*t)^2 :=
    sq_of_norm pairWeight_law.nn (a.drift pairWeight_law.nn
      (fun _ => finiteVec_indicator T (baseEvent T)) ht r hr)
  have part : pairWeight i * sqNorm T (v i) ≤ familySq T pairWeight v :=
    Finset.single_le_sum (f := fun j => pairWeight j * sqNorm T (v j))
      (fun _ _ => mul_nonneg (pairWeight_law.nn _) (sqNorm_nn _ _))
      (Finset.mem_univ i)
  change rootNorm T (v i) ≤ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have u := part.trans bound
  unfold pairWeight at u
  linarith only [sq_nonneg t,u]

def Port (T : Table k) (b : Vectors T (Fin 2))
    (q : S → A → ℝ) (x : S → A → kˣ) (Γ : S → Finset kˣ) (t : ℝ) : Prop :=
  ∀ v, ∀ r ∈ Γ v, ∀ i, let D := action (pairM k) (pairC k) i
      let u := applyOp T D (R (q v) (x v)) (b i)
      rootNorm T (shift T (D r) u - u) ≤ 5*(t/(100*(Fintype.card S:ℝ)^2))

theorem lifted_tests [Fintype H] (a : PairMinima T o t) (ht : 0 ≤ t)
    (Y : Cut S → Finset kˣ) (φ : S → kˣ → kˣ) (C : H → Cut S)
    (inc : products Y φ C ⊆ o.tests) {Γ : S → Finset kˣ}
    (need : ∀ v, liftNeeded Y φ v ⊆ Γ v)
    (port : Port T a.b q x Γ t)
    (r : H → kˣ) (hr : ∀ j, r j ∈ insert 1 (Y (C j))) (i : Fin 2) :
    LiftTests T (action (pairM k) (pairC k) i) q x (a.b i) C r t := by
  refine ⟨fun j v => φ v (r j),fun m => pair_drift a ht i _ (inc (mem_products Y φ C r hr m)),
    fun j v _ => ?_⟩
  have h := port v _ (need v (mem_liftNeeded φ v (hr j))) i
  simpa only [portError,mul_div_assoc] using h

theorem minima_pair_motion (hq : ∀ v, IsLaw (q v)) (v₀ : S)
    (a : PairMinima T o t) (ht : 0 ≤ t)
    (Y : Cut S → Finset kˣ) (φ : S → kˣ → kˣ)
    (inc : requested Y φ ⊆ o.tests) {Γ : S → Finset kˣ}
    (need : ∀ v, liftNeeded Y φ v ⊆ Γ v)
    (port : Port T a.b q x Γ t) (i : Fin 2) :
    PairMotion T (pieces T (action (pairM k) (pairC k) i) q x v₀ (a.b i)) t
      (fun C => (Y C).image (action (pairM k) (pairC k) i)) := by
  apply pair_motion T _ hq x v₀
    (a.b_finite (fun _ => finiteVec_indicator T (baseEvent T)) i) ht Y
  · intro r hr
    exact lifted_tests a ht Y φ alone (fun _ h => inc (Finset.mem_union_left _ h)) need
      port r hr i
  intro C r hr
  exact lifted_tests a ht Y φ (fun _ : Unit => C)
    (fun _ h => inc (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,h⟩))) need port
      (fun _ => r) (fun _ => Finset.mem_insert_of_mem hr) i

#print axioms pair_drift
#print axioms lifted_tests
#print axioms minima_pair_motion
end ConcreteF.TriEnergy.Spectral
