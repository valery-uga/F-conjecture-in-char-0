import RayInitialEnergyDefs

/-!
# Scalar energy estimate (8)

Write the next profile as the average of the S profile at h/s. This
makes both the Jensen step and the lower bound on the cross term
finite changes of variables. No infinite invariant mean is used.
-/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw
open ConcreteF.RayMatrix (Scale UnitBound avg_square avg_diff)
noncomputable section
namespace ConcreteF.RayInitial
variable {k : Type*} [Field k] {H R Q S : Law k} {f : k → ℝ} {ω : ℝ} {w : k}

omit [Field k] in
private theorem product_unit {f g : k → ℝ} (a : UnitBound f) (b : UnitBound g) :
    UnitBound (fun x => f x * g x) := by
  intro x
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a x)).trans (b x)

omit [Field k] in
private theorem sq_unit (a : UnitBound f) : UnitBound (fun x => f x ^ 2) := by
  simp only [pow_two]
  exact product_unit a a

theorem quotient_profile (q : Q = S.quotient S) (f : k → ℝ) (h : k) :
    profile Q f h = S.avg (fun s => profile S f (s⁻¹*h)) := by
  unfold profile
  rw [q,S.quotient_avg,S.swap S (fun s t => f (h*(s/t)))]
  apply S.congr
  intro t _
  apply S.congr
  intro s _
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem Step.jensen (m : Step H R Q S ω w) (b : UnitBound f) :
    energy H Q f ≤ energy H S f + ω := by
  have j : energy H Q f ≤ H.avg (fun h => S.avg (fun s => profile S f (s⁻¹*h)^2)) := by
    apply H.avg_mono
    intro h _
    rw [quotient_profile m.quotient]
    exact avg_square S _
  rw [H.swap S (fun h s => profile S f (s⁻¹*h)^2)] at j
  apply j.trans
  apply S.avg_le
  intro s hs
  have z := (abs_le.mp ((m.hscale _ hs).2 _ (sq_unit (profile_unit (R:=S) b)))).2
  exact (sub_le_iff_le_add'.mp z)

theorem Step.inner (m : Step H R Q S ω w) (b : UnitBound f) :
    energy H S f ≤ H.avg (fun h => f h * profile Q f h) + ω := by
  let x := fun s h => f h * profile S f (s⁻¹*h)
  let y := fun s h => f (h*s) * profile S f h
  have each (s : k) (hs : s ∈ S.support) : H.avg (y s) ≤ H.avg (x s)+ω := by
    have bx : UnitBound (x s) :=
      product_unit b (g:=fun h => profile S f (s⁻¹*h)) (fun _ => profile_unit b _)
    have e := (abs_le.mp ((m.hscale _ hs).1 _ bx)).2
    have id : (fun h => x s (s*h)) = y s := by
      funext h
      dsimp only [x,y]
      rw [inv_mul_cancel_left₀ (S.nz _ hs),mul_comm s h]
    rw [id] at e
    exact sub_le_iff_le_add'.mp e
  have sum := S.avg_mono each
  rw [S.avg_add,S.avg_const,S.swap H y,S.swap H x] at sum
  simp only [x,y,S.avg_mul,S.mul_avg,← quotient_profile m.quotient] at sum
  simp only [energy,profile,pow_two] at sum ⊢
  exact sum

theorem Step.cross_scalar (m : Step H R Q S ω w) (b : UnitBound f)
    {r : k} (hr : r ∈ R.support) :
    H.avg (fun h => f h*profile Q f h) ≤
      H.avg (fun h => f (h*w*r)*profile Q f h) + 2*ω := by
  have nz := mul_ne_zero (R.nz _ hr) m.nonzero
  let x := fun h => f (h*w*r)*profile Q f h
  have xb : UnitBound x :=
    product_unit (f:=fun h => f (h*w*r)) (fun _ => b _) (profile_unit b)
  have e := (abs_le.mp ((m.rwscale _ hr).1 _ xb)).2
  have mv : H.avg (fun h => f h*profile Q f h) ≤
      H.avg (fun h => x ((r*w)⁻¹*h))+ω := by
    apply RayMatrix.avg_plus H
    intro h _
    have id : (r*w)⁻¹*h*w*r = h := by
      rw [show (r*w)⁻¹*h*w*r = (r*w)⁻¹*((r*w)*h) by ring,inv_mul_cancel_left₀ nz]
    dsimp only [x]
    rw [id]
    have v : |f h*(profile Q f ((r*w)⁻¹*h)-profile Q f h)| ≤ ω := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b h)).trans
        (prof_scale b (m.rwscale _ hr).2 h)
    linarith [(abs_le.mp v).1]
  change _ ≤ H.avg x + _
  linarith

theorem Step.cross (m : Step H R Q S ω w) (b : UnitBound f) :
    energy H Q f ≤ H.avg (fun h => profile R f (h*w)*profile Q f h) + 4*ω := by
  have each : H.avg (fun h => f h*profile Q f h) ≤
      R.avg (fun r => H.avg (fun h => f (h*w*r)*profile Q f h) + 2*ω) := by
    apply le_trans (R.avg_const _).symm.le
    exact R.avg_mono fun _ hr => m.cross_scalar b hr
  rw [R.avg_add,R.avg_const,R.swap H (fun r h => f (h*w*r)*profile Q f h)] at each
  simp only [R.avg_mul] at each
  change _ ≤ H.avg (fun h => profile R f (h*w)*profile Q f h) + _ at each
  linarith [m.inner b,m.jensen b]

theorem drop (b : UnitBound f) (m : Step H R Q S ω w) :
    H.avg (fun h => (profile R f (h*w) - profile Q f h)^2) ≤
      energy H R f - energy H Q f + 10*ω := by
  have upper : H.avg (fun h => profile R f (h*w)^2) ≤ energy H R f + ω := by
    have t := (abs_le.mp (m.wscale _ (sq_unit (profile_unit (R:=R) b)))).2
    simp only [mul_comm w] at t
    exact sub_le_iff_le_add'.mp t
  have cross := m.cross b
  have form (x y : ℝ) : (x-y)^2 = x^2-2*(x*y)+y^2 := by ring
  simp only [form,H.avg_add,H.avg_sub,H.mul_avg]
  unfold energy at *
  linarith [m.pos]

#print axioms drop
end ConcreteF.RayInitial
