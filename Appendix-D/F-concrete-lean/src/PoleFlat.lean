import PoleLoss
import WordPlateau

/-!
# A common level for pole tests

Only one-sided change of mass is needed for intersections. Choose a
minimizing pair at each level, then a time with small drop. No global
invariant probability or infinite sequence of averaging laws is used.
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.ManyPole

variable {J K : Type*} [Fintype J] {N : ℕ} {w : J → ℝ} {ρ : ℝ}
variable (I : Finset K) (D : ℕ → K → J → Prop)

def pairWeight (w : J → ℝ) (n : ℕ) (d e : K) :=
  mass w (fun x => D n d x ∧ D n e x)

def Compare (w : J → ℝ) (N : ℕ) (ρ : ℝ) : Prop :=
  ∀ n < N, ∀ d ∈ I, ∀ e ∈ I, d ≠ e → ∀ f ∈ I, ∀ g ∈ I, f ≠ g →
    pairWeight D w (n+1) d e ≤ pairWeight D w n f g + ρ

theorem stable (hn : 0 < N) (nr : (N:ℝ)⁻¹ ≤ ρ)
    (pos : ∀ x, 0 ≤ w x) (unit : ∑ x, w x ≤ 1) {a b : K}
    (ha : a ∈ I) (hb : b ∈ I) (ne : a ≠ b) (h : Compare I D w N ρ) :
    ∃ n < N, ∃ m : ℝ, 0 ≤ m ∧
      (∀ d ∈ I, ∀ e ∈ I, m ≤ pairWeight D w (n+1) d e) ∧
      ∀ d ∈ I, ∀ e ∈ I, d ≠ e → pairWeight D w (n+1) d e ≤ m + 2*ρ := by
  let R := (I ×ˢ I).filter fun p => p.1 ≠ p.2
  have mem (d e) : (d,e) ∈ R ↔ d ∈ I ∧ e ∈ I ∧ d ≠ e := by
    simp only [R,Finset.mem_filter,Finset.mem_product,and_assoc]
  have non : R.Nonempty := ⟨(a,b),(mem a b).mpr ⟨ha,hb,ne⟩⟩
  choose p inside least using (fun n =>
    Finset.exists_min_image R (fun p => pairWeight D w n p.1 p.2) non)
  let f := fun n => pairWeight D w n (p n).1 (p n).2
  have lo (n) : 0 ≤ f n := mass_nn pos _
  have minPair (n d e) (hd : d ∈ I) (he : e ∈ I) (neq : d ≠ e) :
      f n ≤ pairWeight D w n d e := least n (d,e) ((mem d e).mpr ⟨hd,he,neq⟩)
  obtain ⟨n,nl,drop⟩ := WordEst.flat_step hn f lo (mass_unit pos unit _)
  refine ⟨n,nl,f (n+1),lo _,?_,?_⟩
  · intro d hd e he
    by_cases q : d = e
    · subst e
      by_cases da : d = a
      · subst d
        exact (minPair _ _ _ ha hb ne).trans (mass_mono pos fun _ r => ⟨r.1,r.1⟩)
      exact (minPair _ _ _ hd ha da).trans (mass_mono pos fun _ r => ⟨r.1,r.1⟩)
    exact minPair _ d e hd he q
  · intro d hd e he q
    obtain ⟨u,v,t⟩ := (mem (p n).1 (p n).2).mp (inside n)
    refine (h n nl d hd e he q _ u _ v t).trans ?_
    change f n + ρ ≤ _
    linarith only [nr,drop]

#print axioms stable
end ConcreteF.ManyPole
