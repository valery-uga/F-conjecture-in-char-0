import ResidualDiscCells

/-! # Admissible rounding cells inside a complex coordinate -/
open MeasureTheory Set Metric
noncomputable section
namespace ConcreteF.TriEnergy.Residual

variable {X k : Type} {j : k → ℂ} {r s : X → k} {δ R : ℝ}

theorem disc_cell_inside {x y : ℂ} {a b : k} (c : ℂ)
    (hx : x ∈ closedBall c ((1-2*δ)*R))
    (first : ‖x - j a‖ ≤ δ*R) (second : ‖y - j b‖ ≤ δ*R) (eq : b = a) :
    y ∈ closedBall c R := by
  subst b
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  have mid : ‖j a - x‖ ≤ δ*R := by rwa [norm_sub_rev]
  have le := dist_triangle y (j a) c
  have le' := dist_triangle (j a) x c
  simp only [dist_eq_norm] at le le'
  linarith

theorem disc_cells_inside (c : ℂ) (P : X → ℂ)
    (fr : ∀ x, ‖P x - j (r x)‖ ≤ δ*R)
    (fs : ∀ x, ‖P x - j (s x)‖ ≤ δ*R)
    (x : X) (hx : P x ∈ closedBall c ((1-2*δ)*R)) (y : X)
    (hit : r y = r x ∨ s y = r x ∨ r y = s x ∨ s y = s x) :
    P y ∈ closedBall c R := by
  rcases hit with h | h | h | h
  · exact disc_cell_inside c hx (fr x) (fr y) h
  · exact disc_cell_inside c hx (fr x) (fs y) h
  · exact disc_cell_inside c hx (fs x) (fr y) h
  · exact disc_cell_inside c hx (fs x) (fs y) h

theorem disc_cells_loss (c : ℂ) (hr : 0 < R) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2) :
    (discLaw c R).real (closedBall c ((1-2*δ)*R))ᶜ ≤ 4*δ := by
  simpa only [show {z | (1-2*δ)*R < ‖z-c‖} =
      (closedBall c ((1-2*δ)*R))ᶜ by ext; simp [mem_closedBall,dist_eq_norm]] using
    discLaw_interior c hr h0 h1

theorem disc_cells_compare [AddCommGroup k] [Countable k] {Λ : AddSubgroup k}
    {ι : k →+ ℂ} {r s : ℂ → k} {p q : Law k} (c : ℂ)
    (hr : 0 < R) (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2)
    (a : Cells Λ ι r) (b : Cells Λ ι s)
    (rp : Atomic (discLaw c R) r p) (sq : Atomic (discLaw c R) s q)
    (fr : ∀ x, ‖x - ι (r x)‖ ≤ δ*R) (fs : ∀ x, ‖x - ι (s x)‖ ≤ δ*R) :
    Close (8*δ) p q := by
  let _ := discLaw_probability c hr
  rw [show 8*δ = 2*(4*δ) by ring]
  exact a.compare b (discLaw_uniform _ _) rp sq _ (disc_cells_loss c hr h0 h1)
    (disc_cells_inside (j := ι) c id fr fs)

#print axioms disc_cells_inside
#print axioms disc_cells_compare

end ConcreteF.TriEnergy.Residual
