import ObserveRoom

/-! Explicit sample sizes for P. The outer precision is a = 1/t. -/
open scoped Classical
open ConcreteF.Final ConcreteF.CRT
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows.Observe.Counts
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {t N i : ℕ} {s : Schedule N}

theorem room (big : primeP ≤ t) : t+(t+5)+4 ≤ E t := by
  have hi := Regular.p100 big
  have u := Within.start (primeP_prime.two_le.trans big) (le_refl _)
  exact ((u.add (u.add (u.weaken (by omega : 5 ≤ t)))).add
    (u.weaken (by omega : 4 ≤ t))).pay (by omega)

theorem rates (big : primeP ≤ t) (hi : i < N) (low : E t ≤ s.B (i+1))
    (req : matrixDepth (s.B (i+1)) (rows t) (sample t) ≤ s.request i)
    (cap : E (s.D (i+1)) ≤ actionDepth) :
    Rates s i (error t) (loss t) (deviation t) (directions t) (powers t) (sample t)
      (rows t) (digits t) := by
  obtain ⟨a,b,c,d,f,_⟩ := paid big
  obtain ⟨t100,rt,_,_⟩ := bounds big
  obtain ⟨l,hp,_⟩ := order big
  have tp := primeP_prime.pos.trans_le big
  have hpos := tp.trans_le rt
  have kpos := tp.trans_le l
  have ec : 0 ≤ error t := inv_nonneg.mpr (Nat.cast_nonneg _)
  have eo : error t ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp)
  have p := test_price big
  have lte : lineDepth (s.B (i+1))+2 ≤ s.request i :=
    (Nat.add_le_add le_rfl (by decide : 2 ≤ 6)).trans
      ((line_tiny _ _ _).trans ((Nat.le_add_right _ 10).trans req))
  have q := small_errors big
  have bs := (s.big i).trans (s.base i)
  have up := (E.grows _).trans (s.later i hi)
  have bound := (room (bs.trans up)).trans cap
  refine ⟨⟨ec,eo,d.trans low,f.trans low,p.1,p.2,hp,c.trans low,root big,lte⟩,
    inv_pos.mpr (Nat.cast_pos.mpr tp),q.2.1,q.2.2,by omega,kpos,?_,?_,
    inv_nonneg.mpr (Nat.cast_nonneg _),?_,a.trans low,b.trans low,req,?_,by omega⟩
  · unfold rows loss
    push_cast
    exact le_of_eq (by field_simp)
  · unfold digits
    push_cast
    gcongr
    norm_num
  · unfold deviation digits
    push_cast
    rw [one_div]
  have mem := (memory (s.big _) (a.trans low) (c.trans low)).trans
    ((E.mono req).trans ((before _).trans ((s.narrow i hi).trans (s.base i))))
  omega

#print axioms rates
end ConcreteF.Windows.Observe.Counts
