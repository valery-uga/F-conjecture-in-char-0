import ObserveLaw

/-! Elementary symmetric sums of commuting positive contractions. -/
open scoped Classical
open Finset ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G I : Type*} [Field k] [CommGroup G] {T : Table k} {D : G →* Posn k}
variable {A : Type*} [Fintype A] [Fintype I] {q : A → ℝ}

omit [Fintype I] in
theorem factor_prod {u : I → Op G} {a : I} {s : Finset I} {b : Op G}
    (c : ∀ i, Contracts T D (u i)) (h : a ∈ s) (g : Factor T D (u a) b) :
    Factor T D (∏ i ∈ s, u i) b := by
  rw [←mul_prod_erase s u h]
  exact g.more (contracts_prod _ (fun i _ => c i))

theorem resolves (hq : IsLaw q) (w : A → G) (x : I → I → I → A → G) (n : ℕ)
    (decomp : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ a,
      w a = x i j l a * x j i l a * x l i j a)
    (J : Finset I) (card : J.card = 3) :
    Resolves T D q w n (∏ i ∈ J, P (draws I q n) (word (x i) n)) := by
  simp only [word_avg]
  let u := fun i j l => half q (x i j l) ^ n
  have c (i j l) : Contracts T D (u i j l) :=
    Contracts.pow (fun _ h => half_norm D hq (x i j l) h) n
  have d (i j) : Contracts T D (∏ l, u i j l) := contracts_prod _ (fun l _ => c i j l)
  have e (i) : Contracts T D (∏ j, ∏ l, u i j l) := contracts_prod _ (fun j _ => d i j)
  have f (i j l) (h : i ∈ J) : Factor T D (∏ t ∈ J, ∏ a, ∏ b, u t a b) (u i j l) :=
    factor_prod e h (factor_prod (d i) (mem_univ j)
      (factor_prod (c i j) (mem_univ l) ⟨1,contracts_one,(mul_one _).symm⟩))
  obtain ⟨i,j,l,ij,il,jl,rfl⟩ := card_eq_three.mp card
  exact ⟨x i j l,x j i l,x l i j,decomp i j l ij il jl,
    f i j l (by simp),f j i l (by simp),f l i j (by simp)⟩

#print axioms resolves
end ConcreteF.Windows.Observe
