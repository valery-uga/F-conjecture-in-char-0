import FROddDefs
import FRMom

/-!
# From the deterministic sampling tests to the odd-event moments

We need the three list bounds only on the original colorings. They hold
for every naming because seeing all active colors is unchanged by the
permutation. The eight-point tests are supplied for every naming.
-/

open RationalSections.Compactness RationalSections.Rooted
open scoped Classical BigOperators
noncomputable section
namespace ConcreteF.Final

variable {I R : Type*} [Fintype I] [CommRing R] [Fintype R]

structure SampleTests (w : I → ℝ) (χ : I → Coloring R)
    (N M : ℕ) (T3 Tn Tl e : ℝ) : Prop where
  triple : ∀ f : Fin 3 → Pt R, mass w (fun i => allActive (χ i ∘ f)) ≤ T3
  plane : ∀ f : Fin (3*N) → Pt R, mass w (fun i => allActive (χ i ∘ f)) ≤ Tn
  line : ∀ (x u : Pt R) (s : Fin (2*M) → R) (z : Pt R),
    mass w (fun i => allActive (fun j : Option (Fin (2*M)) =>
      χ i (j.elim z (fun l => linePt x u (s l))))) ≤ Tl
  starTest : ∀ p : Paint, ∀ x U V : Pt R, basis U V → ∀ l m r : R,
    mass w (fun i => star (recol p (χ i)) x U V l m r) ≤ 8*e

private theorem allActive_unpaint {A : Type*} (p : Paint) (c : A → Fin 4)
    (ha : allActive (p.val ∘ c)) : allActive c := by
  have h (d : Fin 4) (hd : d ≠ 0) : ∃ j, c j = d := by
    have pn : p.val d ≠ 0 := fun q => hd (p.val.injective (q.trans p.property.symm))
    have or3 : p.val d = 1 ∨ p.val d = 2 ∨ p.val d = 3 := by omega
    have hit : ∃ j, (p.val ∘ c) j = p.val d := by
      rcases or3 with e | e | e
      · rw [e]; exact ha.1
      · rw [e]; exact ha.2.1
      · rw [e]; exact ha.2.2
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,p.val.injective hj⟩
  exact ⟨h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem oddMoments_of_samples (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (χ : I → Coloring R)
    {N M : ℕ} {d θ T3 Tn Tl e h B : ℝ} (hN : 0 < N) (hM : 0 < M)
    (hd : d ≤ 1 / (N : ℝ)) (hθ : θ ≤ 1 / (M : ℝ))
    (s : SampleTests w χ N M T3 Tn Tl e) (p : Paint)
    (hb : ∀ x u v : Pt R, basis u v → mass w (fun i => bad (recol p (χ i)) x u v h) ≤ B) :
    OddMoments w (fun i => recol p (χ i)) d θ h
      (T3/6) (8*Tn/(N:ℝ)^3) (4*Tl/(M:ℝ)^2) B := by
  refine ⟨mom_triple w _ ?_,mom_small w hw _ hN hd ?_,fun x u =>
    mom_line w hw _ x u hM hθ ?_,hb⟩
  · intro f
    exact (mass_mono hw (fun i => allActive_unpaint p (χ i ∘ f))).trans (s.triple f)
  · intro f
    exact (mass_mono hw (fun i => allActive_unpaint p (χ i ∘ f))).trans (s.plane f)
  · intro f z
    refine le_trans (mass_mono hw ?_) (s.line x u f z)
    intro i
    exact allActive_unpaint p (fun j : Option (Fin (2*M)) =>
      χ i (j.elim z (fun l => linePt x u (f l))))

#print axioms oddMoments_of_samples

end ConcreteF.Final
