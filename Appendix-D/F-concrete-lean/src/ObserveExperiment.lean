import ObserveResolve

/-! Elementary symmetric sums of commuting positive contractions. -/
open scoped Classical
open Finset ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {k G I : Type*} [Field k] [CommGroup G] {T : Table k} {D : G →* Posn k}
variable {A : Type*} [Fintype A] [Fintype I] {q : A → ℝ}
variable {e δ : ℝ} {Y f : T.Point → ℝ}

theorem experiment (hq : IsLaw q) (w : A → G) (hf : FiniteVec T f)
    (x : I → I → I → A → G) (n : ℕ)
    (decomp : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ a,
      w a = x i j l a * x j i l a * x l i j a)
    (he : 0 ≤ e) (hd : 0 ≤ δ) (samples : 12 ≤ e * Fintype.card I)
    (powers : 36 * (Fintype.card I:ℝ)^3 ≤ e * (n+1:ℝ))
    (eq : Y = applyOp T D (P q w) f)
    (ds : ∀ a, rootNorm T (shift T (D (w a)) Y - Y) ≤ 2*δ)
    (h : Posn k) (v : I → G)
    (diff : ∀ i a b, rootNorm T
      (shift T (D ((word (x i) n a)⁻¹ * word (x i) n b)) Y - Y) ≤ 2*δ)
    (move : ∀ i a b, ∃ m : Posn k, m*h =
      D ((word (x i) n a)⁻¹ * (v i * word (x i) n b))*m ∧
      rootNorm T (shift T m f - f) ≤ δ) :
    pair T f (shift T h f) ≤ sqNorm T Y + 2*e*sqNorm T f + 14*(rootNorm T f * δ) :=
  direction D hq w hf (fun _ => draws_law (I:=I) hq n) (fun i => word (x i) n)
    univ (fun J hj => resolves hq w x n decomp J (mem_powersetCard.mp hj).2)
    he hd (by rwa [card_univ]) (by rwa [card_univ]) eq ds diff h v move

#print axioms experiment
end ConcreteF.Windows.Observe
