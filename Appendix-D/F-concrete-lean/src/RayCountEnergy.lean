import RayCountTable
import RayInitialControl

/-!
# Transport of the common scalar bound to the two indicated rays

This proves the inclusion estimate in Note D, (9). The smaller array
B₁ is embedded into the larger B₂ by the inverse of gᵤᵥ. Amplitudes
and the independent H sample are unchanged.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayInitial
open ConcreteF.RayLaw (Law)
noncomputable section
namespace ConcreteF.RayCount
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem wgt_under {I J : Type*} [Fintype I] [Fintype J]
    {w : I → ℝ} {μ : J → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (L : I ↪ J) (wt : ∀ i, μ (L i) = w i)
    (P : I → Prop) (Q : J → Prop) (incl : ∀ i, P i → Q (L i))
    (f : I → ℝ) (g : J → ℝ) (nn : ∀ j, 0 ≤ g j)
    (exactAt : ∀ i, f i = g (L i)) :
    wgt w (fun i => flag (P i)*f i) ≤ wgt μ (fun j => flag (Q j)*g j) := by
  let r : J → ℝ := fun j => μ j * (flag (Q j) * g j)
  have rn (j : J) : 0 ≤ r j := mul_nonneg (hμ _) (mul_nonneg (flag_nn _) (nn _))
  calc
    _ ≤ ∑ i, r (L i) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [r]
      rw [← wt i,exactAt]
      apply mul_le_mul_of_nonneg_left _ (hμ _)
      exact mul_le_mul_of_nonneg_right (flag_mono (incl i)) (nn _)
    _ = ∑ j ∈ Finset.univ.image L, r j := (Finset.sum_image L.injective.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => rn j)

variable {a b e : ℕ} {u v : Ground}
  (T : Table Ground) (H R Q B : Law Ground) (p : Paint)

def inverseRows (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b) :
    Rows T a H ↪ Rows T b H :=
   Function.Embedding.prodMap
     (T.starsInject (Finset.Subset.refl _) (g_depth hu hv).inv room)
       (Function.Embedding.refl _)

theorem inverse_read (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (j : Rows T a H) (x : RatFunc Ground) :
    read T b H p (inverseRows T H hu hv room j) x = read T a H p j (g u v x) := by
  have h := T.starsInject_read (Finset.Subset.refl _) (g_depth hu hv).inv room j.1 x
  rw [inv_inv] at h
  exact congrArg p.val h

theorem inverse_zero_ray (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (j : Rows T a H) (s : Ground) :
    read T b H p (inverseRows T H hu hv room j) (ray 0 s) = read T a H p j (ray u s) := by
  have h := g_ray u v u s ne
  rw [sub_self,zero_div] at h
  rw [inverse_read,h]

theorem inverse_one_ray (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (j : Rows T a H) (s : Ground) :
    read T b H p (inverseRows T H hu hv room j) (ray 1 s) = read T a H p j (ray v s) := by
  have h := g_ray u v v s ne
  rw [div_self (sub_ne_zero.mpr ne.symm)] at h
  rw [inverse_read,h]

theorem inverse_event (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (j : Rows T a H) {A : Finset Ground}
    (ev : Euv A u v (read T a H p j)) :
    Euv A 0 1 (read T b H p (inverseRows T H hu hv room j)) := by
  obtain ⟨z,c,⟨s,hs,cs⟩,⟨t,ht,dt⟩⟩ := ev
  refine ⟨?_,?_,⟨s,hs,?_⟩,⟨t,ht,?_⟩⟩
  · rw [inverse_read,g_zero,z]
  · intro x hx r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · rw [inverse_zero_ray T H p hu hv room ne]
      exact c u (by simp) r hr
    · rw [inverse_one_ray T H p hu hv room ne]
      exact c v (by simp) r hr
  · rw [inverse_zero_ray T H p hu hv room ne,cs]
  · rw [inverse_one_ray T H p hu hv room ne,dt]

def sq (R Q B : Law Ground) (color : Fin 4) (h : Ground) (f : Ground → Fin 4) :=
  B.avg (fun x => (profile R (fun s => flag (f s = color)) (h*x) -
                   profile Q (fun s => flag (f s = color)) h)^2)

def moveCost (b : ℕ) (A : Finset Ground) (u v l : Ground) (color : Fin 4) :=
  wgt (weight T b H) (fun j => flag (Euv A u v (read T b H p j)) *
     sq R Q B color j.2.val (fun s => read T b H p j (ray l s)))

theorem cost (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (A : Finset Ground) (color : Fin 4) (l l' : Ground)
    (same : ∀ j s, read T b H p (inverseRows T H hu hv room j) (ray l' s) =
                     read T a H p j (ray l s)) :
    moveCost T H R Q B p a A u v l color ≤ moveCost T H R Q B p b A 0 1 l' color := by
  refine wgt_under (weight_nn T b H) (inverseRows T H hu hv room) (fun _ => rfl)
    _ _ (fun j h => inverse_event T H p hu hv room ne j h) _ _ ?_ ?_
  · intro j
    exact B.avg_nonneg (fun _ _ => sq_nonneg _)
  · intro j
    exact congrArg (sq R Q B color j.2.val) (funext (same j)).symm

theorem cost_first (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (A : Finset Ground) (color : Fin 4) :
    moveCost T H R Q B p a A u v u color ≤ moveCost T H R Q B p b A 0 1 0 color :=
  cost T H R Q B p hu hv room ne A color u 0
     (inverse_zero_ray T H p hu hv room ne)

theorem cost_second (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) (A : Finset Ground) (color : Fin 4) :
    moveCost T H R Q B p a A u v v color ≤ moveCost T H R Q B p b A 0 1 1 color :=
  cost T H R Q B p hu hv room ne A color v 1
    (inverse_one_ray T H p hu hv room ne)

/-- The control is definitionally the scalar-control input from
RayInitialControl, with the larger weight kept on the source side. -/
def rowControl (b : ℕ) (A : Finset Ground) (u v l : Ground) (color : Fin 4) (δ : ℝ) :=
  Control (T.W (T.expand omegaK b)) H R Q B
    (fun j => Euv A u v (p.val ∘ T.χ (T.expand omegaK b) j))
    (fun j t => flag (p.val (T.χ (T.expand omegaK b) j (ray l t)) = color)) δ

theorem control_first (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) {A : Finset Ground} {c : Fin 4} {δ : ℝ}
    (h : rowControl T H R Q B p b A 0 1 0 c δ) :
    rowControl T H R Q B p a A u v u c δ :=
  (cost_first T H R Q B p hu hv room ne A c).trans h

theorem control_second (hu : RatFunc.C u ∈ opSet omegaK e)
    (hv : RatFunc.C v ∈ opSet omegaK e) (room : e+2+(e+2)+8+a+4 ≤ b)
    (ne : u ≠ v) {A : Finset Ground} {c : Fin 4} {δ : ℝ}
    (h : rowControl T H R Q B p b A 0 1 1 c δ) :
    rowControl T H R Q B p a A u v v c δ :=
  (cost_second T H R Q B p hu hv room ne A c).trans h

#print axioms control_first
#print axioms control_second
#print axioms inverse_event
#print axioms cost_first
#print axioms cost_second
end ConcreteF.RayCount
