import SpectralLead

/-!
# Simultaneous leading-ratio estimates for the actual lifts

At each place the ideal scalar in every other coordinate equals one.
Consequently only that place contributes to the ideal leading ratio.
All factors of the actual lifted ratio are retained in the error bound.
-/

open scoped Classical BigOperators
open ConcreteF.TriEnergy.Tree ConcreteF.TriEnergy.Signed
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

variable {B U : Type*} [Fintype U] {S : Places}
    {φ : ↥S → Groundˣ → Groundˣ} {N M n j e d h : ℕ} {L : ℕ → ℕ}

def leadNeed (S : Places) (U : Type*) [Fintype U] (L : ℕ → ℕ)
    (j M N n : ℕ) := siteNeed U L j M N (prodNeed S.card n)

theorem leadNeed_pos (S : Places) (U : Type*) [Fintype U] (L : ℕ → ℕ)
    (j M N : ℕ) (hn : 0 < n) : 0 < leadNeed S U L j M N n :=
  siteNeed_pos U L j M N (prodNeed_pos _ hn)

def liftedGen (φ : ↥S → Groundˣ → Groundˣ)
    (g : ↥S → U → Groundˣ) (j : ↥S) (a : U) := φ j (g j a)

def idealGen (g : ↥S → U → Groundˣ) (v j : ↥S) (a : U) :=
  if j = v then g j a else 1

omit [Fintype U] in
theorem Lifts.near (l : Lifts S d h e φ) (g : ↥S → U → Groundˣ)
    (hg : ∀ j a, RatFunc.C (g j a).val ∈ opSet omegaK d) (v j : ↥S) (a : U) :
    Near (placeNorm v.val) h (liftedGen φ g j a) (idealGen g v j a) := by
  have eq : (idealGen g v j a).val = target j (g j a) v.val := by
    by_cases h : j = v
    · subst j; simp [idealGen,target]
    simp [idealGen,target,h,show j.val ≠ v.val from fun w => h (Subtype.ext w)]
  constructor
  · rw [eq]; exact l.fwd _ _ (hg j a) _ v.property
  rw [eq]; exact l.back _ _ (hg j a) _ v.property

theorem amp_trivial {G : Type*} [CommGroup G] (U : Type*) [Fintype U] (L : ℕ → ℕ)
    (j : ℕ) (a : Amp U L j) : ampWord (fun _ => (1:G)) L j a = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [ampWord,powerWord,ih]

variable (rank : ↥S → B → Fin (3*N)) (g : ↥S → U → Groundˣ) (sign r : ↥S → U)

def wordTarget (M : ℕ) (v : ↥S) (a : Targets B (↥S) (Amp U L j)) :=
  levelValue (ampWord (g v) L j (a.2 v)) (g v (r v)) M (rank v a.1).val

def localTerm (M : ℕ) (a b c : Targets B (↥S) (Amp U L j)) (v : ↥S) :=
  site (ampWord (g v) L j) (g v (sign v)) (g v (r v)) M
    (a.2 v) (b.2 v) (c.2 v) (rank v a.1) (rank v b.1) (rank v c.1)

theorem lead_eq (M : ℕ) (a b c : Targets B (↥S) (Amp U L j)) :
    lead rank (fun v => ampWord (g v) L j)
      (fun v => g v (sign v)) (fun v => g v (r v)) M a b c =
      ∏ v, localTerm rank g sign r M a b c v := by
  unfold lead ratioMany
  apply Finset.prod_congr rfl
  intro v _
  simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and,localTerm,site]

theorem ideal_identity (M : ℕ) (v : ↥S)
    (a b c : Targets B (↥S) (Amp U L j)) :
    (∏ u, localTerm rank (idealGen g v) sign r M a b c u) =
      localTerm rank g sign r M a b c v := by
  rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ _)]
  · have eq : idealGen g v v = g v := by funext a; simp [idealGen]
    rw [localTerm,eq,localTerm]
  intro i _ ne
  have eq : idealGen g v i = fun _ => 1 := by funext a; simp [idealGen,ne]
  have one : ampWord (idealGen g v i) L j = fun _ => 1 :=
    by rw [eq]; exact funext (amp_trivial U L j)
  rw [localTerm,one,eq]
  exact site_trivial _ _ _ _ _ _ _

theorem lead_approx (M : ℕ) (l : Lifts S d h e φ)
    (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (hn : 0 < n) (precision : leadNeed S U L j M N n ≤ h)
    (a b c : Targets B (↥S) (Amp U L j)) (v : ↥S) :
    Near (placeNorm v.val) n
      (lead rank (fun u => ampWord (liftedGen φ g u) L j)
        (fun u => liftedGen φ g u (sign u)) (fun u => liftedGen φ g u (r u)) M a b c)
      (localTerm rank g sign r M a b c v) := by
  rw [lead_eq,← ideal_identity rank g sign r M v]
  apply near_product Finset.univ _ _ (m := S.card) (by simp) hn
  intro u _
  exact near_site (prodNeed_pos _ hn) (fun z =>
    (l.near g hg v u z).relax (leadNeed_pos S U L j M N hn) precision)
    (sign u) (r u) _ _ _ _ _ _

def wordRank (v : ↥S) (a : Targets B (↥S) (Amp U L j)) := (rank v a.1).val

theorem signed_approx (M : ℕ) (l : Lifts S d h e φ)
    (hg : ∀ v a, RatFunc.C (g v a).val ∈ opSet omegaK d)
    (hs : ∀ v, g v (sign v) = -1)
    (hn : 0 < n) (precision : leadNeed S U L j M N n ≤ h)
    (a b c : Targets B (↥S) (Amp U L j)) (sep : separatedAt (wordRank rank) a b c)
    (v : ↥S) :
    let h' := fun z => leadValue (wordTarget rank g r M v a).val
      (wordTarget rank g r M v z).val (wordRank rank v a) (wordRank rank v z)
    placeNorm v.val ((lead rank (fun u => ampWord (liftedGen φ g u) L j)
        (fun u => liftedGen φ g u (sign u)) (fun u => liftedGen φ g u (r u)) M a b c).val /
        (h' b / h' c) - 1) ≤ (n:ℝ)⁻¹ := by
  have h := (lead_approx rank g sign r M l hg hn precision a b c v).fwd
  have hne : rank v a.1 ≠ rank v b.1 :=
    fun z => (sep v).1 (congrArg Fin.val z)
  rw [localTerm,hs v,site_formula _ _ _ _ _ _ _ _ _ hne] at h
  exact h

#print axioms signed_approx
end ConcreteF.TriEnergy.Spectral
