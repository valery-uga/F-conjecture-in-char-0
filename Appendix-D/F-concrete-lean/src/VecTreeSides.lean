import VecTreeRows

/-!
# Individual bounds on the selected side averages
-/
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.Motions
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {k : Type*} [Field k] {I J G : Type*} [Fintype I] [Group G] {T : Table k}
    {w : I → ℝ} {W : T.Active → Prop} {t : ℝ}

theorem Minima.indicator_bounds {D : I → G →* Posn k} {o : Offer G J}
    (a : Minima T D w (fun _ => indicator T W) o t)
    (size : mass T.wt W = 1) (i : I) :
    0 ≤ a.b i ∧ (∀ x, a.b i x ≤ 1) ∧ rootNorm T (a.b i) ≤ 1 := by
  have pos : 0 ≤ a.b :=
    average_nonnegative T D a.first.1 Subtype.val (fun _ => indicator_nonnegative T W)
  refine ⟨pos i,fun x => ?_,?_⟩
  · exact a.first.1.le (f := fun r => shift T (D i r.val) (indicator T W) x)
      (fun _ => flag_le _)
  · refine (rootNorm_mix_shift_le T a.first.1 (fun r => D i r.val)
      (finiteVec_indicator T W)).trans ?_
    rw [rootNorm,sqNorm_indicator,size,Real.sqrt_one]

theorem Minima.indicator_drift {m c : I → k} {o : Offer kˣ J}
    (a : Minima T (action m c) w (fun _ => indicator T W) o t)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) (i : I) (wi : 1/4 ≤ w i) :
    ∀ x ∈ o.tests,
      rootNorm T (shift T (rowOp (m i) (c i) x) (a.b i) - a.b i) ≤ 4*t :=
  fun x hx => a.component hw (fun _ => finiteVec_indicator T W) ht x hx i wi

theorem Minima.indicator_support {m c : I → k} {o : Offer kˣ J}
    (a : Minima T (action m c) w (fun _ => indicator T W) o t)
    {z : k} {e : ℕ} (i : I) (hm : RatFunc.C (m i) ∈ opSet z e)
    (hc : RatFunc.C (c i) ∈ opSet z e) (hr : ∀ r ∈ o.center, RatFunc.C (r:k) ∈ opSet z e)
    (x : T.Point) (hx : x.1 ∉ T.expand z (e+3)) : a.b i x = 0 := by
  apply mix_support T a.p (fun r => shift T (rowOp (m i) (c i) r.val) (indicator T W))
    (T.expand z (e+3)) _ x hx
  exact fun r => shift_support T (rowOp_small hm hc (hr r.val r.property))
    _ (TriEnergy.indicator_support T W)

#print axioms Minima.indicator_bounds
#print axioms Minima.indicator_drift
#print axioms Minima.indicator_support
end ConcreteF.TriEnergy.Tree
