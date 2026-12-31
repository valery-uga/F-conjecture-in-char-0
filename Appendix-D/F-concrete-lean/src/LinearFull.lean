import LinearWeak

/-!
# From a named parent triangle to a full certificate in its chart

The total loss is at most 32/u. The input u can be increased before
applying the result to a family of possible parent triangles.
-/
open scoped Classical
open RationalSections.LabelHeight RationalSections.Compactness
open ConcreteF.Final ConcreteF.Physical ConcreteF.Windows ConcreteF.Motions
open ConcreteF.SecondChart (Good Bdd gT Ordered)
noncomputable section
namespace ConcreteF.LinearChild
set_option maxHeartbeats 1050000
set_option maxRecDepth 4400

variable {T : Table Ground} {m : Posn Ground} {u d : ℕ} {x y z : Pt Ground}

theorem complete (core : Core T) (big : primeP ≤ u) (hm : small omegaK u m)
    (room : jump 29 u ≤ d) (paid : d ≤ actionDepth) :
    mass T.wt (fun i => Weak (plane u) (T.colors i ∘ m) ∧
      ¬ Cert (plane d) (T.colors i ∘ m)) ≤ 2*loss u := by
  obtain ⟨r,t,v,a,b,c,h⟩ := Two.request core big hm room paid
  have uv := a.ur.trans (show r ≤ v by omega)
  have vp := ((jump 7).grows v).trans (c.trans paid)
  have two := Two.doubles core a hm b vp h
  have three := (Third.complete core (big.trans uv) c paid (hm.mono uv)).trans
    (WordEst.inv_mono a.u100 uv)
  rw [loss,two_mul]
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn two three)
  rintro i ⟨w,n⟩
  by_cases e : Doubles (plane v) (T.colors i ∘ m)
  · exact .inr ⟨w.mono (plane_mono uv),e,n⟩
  exact .inl ⟨w,e⟩

theorem full (core : Core T) (big : primeP ≤ u)
    (h : Good x y z) (hx : Bdd omegaK u x) (hy : Bdd omegaK u y) (hz : Bdd omegaK u z)
    (room : jump 104 u ≤ d) (paid : d ≤ actionDepth) :
    mass T.wt (fun i => Cert (plane u) (T.colors i) ∧
      Ordered (T.colors i) x y z ∧ ¬Cert (plane d) (T.colors i ∘ gT h)) ≤ 32*loss u := by
  have dep : jump 29 (jump 103 u) ≤ d :=
    (jump_comp (by decide : 29 < 104) (by decide : 103 < 104)).trans room
  have early := ((jump 29).grows _).trans dep
  have entrance : u+5 ≤ jump 103 u := (Child.cheap_chart big).trans (jump_order (by decide) _)
  have old := (jump 103).grows u
  have a := weak core big h hx hy hz le_rfl (early.trans paid)
  have b := (complete core (big.trans old)
    ((SecondChart.small_gT h hx hy hz).mono entrance) dep paid).trans
    (mul_le_mul_of_nonneg_left (WordEst.inv_mono (Regular.p100 big) old) (by norm_num : (0:ℝ) ≤ 2))
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn a b).trans_eq (by unfold loss; ring))
  rintro i ⟨cert,ord,bad⟩
  by_cases q : Weak (plane (jump 103 u)) (T.colors i ∘ gT h)
  · exact .inr ⟨q,bad⟩
  exact .inl ⟨cert,ord.normalized,q⟩

#print axioms complete
#print axioms full
end ConcreteF.LinearChild
