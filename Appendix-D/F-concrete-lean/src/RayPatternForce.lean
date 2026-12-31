import RayPatternChart

/-! The local numerical tests force the missing color on the opposite ray. -/
open scoped Classical
open RationalSections RationalSections.LabelHeight RationalSections.Compactness
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k] {h a p q r r' s c i z : k}
    {S T : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}

/-- The two points of the opposite pair can be interchanged. -/
theorem excludeEither (ex : ExcludesOn T χ)
    {u v : RatFunc k} {l m t : k}
    (o : 0 ∈ T) (hu : u ∈ T) (hv : v ∈ T)
    (hl : RatFunc.C l ∈ T) (hm : RatFunc.C m ∈ T) (ht : RatFunc.C t ∈ T)
    (us : isSection u) (vs : isSection v) (ind : independent u v)
    (l0 : l ≠ 0) (l1 : l ≠ 1) (m0 : m ≠ 0) (m1 : m ≠ 1) (lm : l ≠ m) (t1 : t ≠ 1)
    (hc : χ 0 = 1)
    (mixed : (χ (RatFunc.C l*u) = 2 ∧ χ (RatFunc.C m*u) = 0) ∨
             (χ (RatFunc.C l*u) = 0 ∧ χ (RatFunc.C m*u) = 2))
    (hlv : χ ((1-RatFunc.C l)*v) = 3)
    (hmv : χ ((1-RatFunc.C m)*v) = 3)
    (htu : χ (RatFunc.C t*u) = 2)
    (last : χ (RatFunc.C l*RatFunc.C m*u +
       (1-RatFunc.C l)*(1-RatFunc.C m)*v) = 3) :
    χ ((1-RatFunc.C t)*v) ≠ 0 := by
  let e : Paint := ⟨Equiv.refl _,rfl⟩
  intro ht0
  rcases mixed with ⟨a,b⟩|⟨a,b⟩
  · apply ex.linear o hu hv hl hm ht us vs ind l0 l1 m0 m1 lm t1 e
    unfold eight
    simp only [zero_add]
    exact ⟨hc,a,hlv,b,hmv,htu,ht0,last⟩
  · apply ex.linear o hu hv hm hl ht us vs ind m0 m1 l0 l1 lm.symm t1 e
    unfold eight
    simp only [zero_add]
    rw [mul_comm (RatFunc.C m) (RatFunc.C l),mul_comm (1-RatFunc.C m) (1-RatFunc.C l)]
    exact ⟨hc,b,hmv,a,hlv,htu,ht0,last⟩

theorem noThird (lines : LinesOn S χ) (ho : 0 ∈ S)
    (hc : χ 0 = 1) {u : RatFunc k} {x y : k}
    (mx : RatFunc.C x*u ∈ S) (my : RatFunc.C y*u ∈ S)
    (p : χ (RatFunc.C x*u) = 2) (q : χ (RatFunc.C y*u) = 3) : False := by
  apply lines 0 u 0 x y
  · simpa using ho
  · simpa using mx
  · simpa using my
  · simpa using hc
  · simpa using p
  · simpa using q

/-- The one-ray opposite-color hypothesis and the absence of B give C,A. -/
theorem opposite (lines : LinesOn S χ) (ho : 0 ∈ S) (hc : χ 0 = 1)
    {x y : k} (mx : point h c x ∈ S) (my : point h c y ∈ S)
    (bx : χ (point h c x) ≠ 1) (by' : χ (point h c y) ≠ 1)
    (diff : ¬ (χ (point h c x) = 2 ↔ χ (point h c y) = 2)) :
    (χ (point h c x) = 2 ∧ χ (point h c y) = 0) ∨
    (χ (point h c x) = 0 ∧ χ (point h c y) = 2) := by
  by_cases p : χ (point h c x) = 2
  · have n : χ (point h c y) ≠ 3 := fun y3 => noThird lines ho hc mx my p y3
    have m : χ (point h c y) ≠ 2 := fun y2 => diff (iff_of_true p y2)
    exact .inl ⟨p,by omega⟩
  · have y2 : χ (point h c y) = 2 := by
      by_contra m
      exact diff (iff_of_false p m)
    have n : χ (point h c x) ≠ 3 := fun x3 => noThird lines ho hc my mx y2 x3
    exact .inr ⟨by omega,y2⟩

/-- Only the operation-depth inputs, before adding the eight readings
and the auxiliary ninth point. -/
structure Ready (T : Finset (RatFunc k)) (h c i a p q r r' s z : k) : Prop where
  u : U h c a p q s ∈ T
  v : W h c i r r' s ∈ T
  l : RatFunc.C (coef a q s) ∈ T
  m : RatFunc.C (coef a p s) ∈ T
  t : RatFunc.C (interp (coef a q s) (coef a p s) z) ∈ T

theorem Data.force (A : Data h a p q r r' s)
    {w : k} {d : ℕ} (hs : opSet w (d+5) ⊆ S)
    (ex : ExcludesOn (opSet w d) χ) (lines : LinesOn S χ)
    (ready : Ready (opSet w d) h c i a p q r r' s z)
    (hc : χ 0 = 1)
    (bx : χ (point h c (1/p)) ≠ 1) (by' : χ (point h c (1/q)) ≠ 1)
    (diff : ¬ (χ (point h c (1/p)) = 2 ↔ χ (point h c (1/q)) = 2))
    (left : χ (step h c i r) = 3)
    (right : χ (step h c i r') = 3)
    (third : χ (step h c (i+a) s) = 3)
    (zC : χ (point h c (interp (1/p) (1/q) z)) = 2)
    (hz : z ≠ r'/(r'-r))
    (nb : χ (target h c i r r' z) ≠ 1) :
    χ (target h c i r r' z) = 3 := by
  have m := StarIn.of_ops (opSet_zero w d) ready.u ready.v ready.l ready.m ready.t
  have o : 0 ∈ S := hs m.center
  have mx := hs m.first
  have my := hs m.third
  rw [zero_add,(A.u_eq c).1] at mx
  rw [zero_add,(A.u_eq c).2] at my
  obtain ⟨l0,l1,m0,m1,lm⟩ := A.params
  have gn := excludeEither ex (opSet_zero w d) ready.u ready.v ready.l ready.m ready.t
    ((axis_section c).scale _) ((dir_section c i).scale _) (A.indep c i)
    l0 l1 m0 m1 lm (A.no_exception hz) hc
  rw [(A.u_eq c).1,(A.u_eq c).2,(A.w_eq c i).1,(A.w_eq c i).2,
      A.corner c i,A.u_interp c z,A.w_interp c i z] at gn
  have g0 := gn (opposite lines o hc mx my bx by' diff) left right zC third
  have mc := hs m.sixth
  have md := hs m.second
  rw [zero_add,A.w_interp c i z] at mc
  rw [zero_add,(A.w_eq c i).1] at md
  have g2 : χ (target h c i r r' z) ≠ 2 :=
    fun bad => noThird lines o hc mc md bad left
  omega

#print axioms Data.force
end ConcreteF.RayPattern
