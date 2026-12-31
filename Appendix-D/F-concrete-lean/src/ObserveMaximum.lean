import ObserveAny

/-! A maximum over all displacements exists because only finitely many
subsets of the active table can change color. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.SecondChart ConcreteF.CRT ConcreteF.Motions
open RationalSections.Localization (PrimeOf)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 850000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {V X : Type} [Fintype V] {T : Table Ground}

theorem maximize {P : V → X → Prop} (ex : ∀ v, ∃ x, P v x)
    (A : V → X → T.Active → Prop) {e : ℝ}
    (all : ∀ b : V → X, (∀ v, P v (b v)) → ∑ v, mass T.wt (A v (b v)) ≤ e) :
    ∃ r : V → ℝ, ∑ v, r v ≤ e ∧ ∀ v x, P v x → mass T.wt (A v x) ≤ r v := by
  have best (v : V) : ∃ x, P v x ∧ ∀ y, P v y → mass T.wt (A v y) ≤ mass T.wt (A v x) := by
    let S := Finset.univ.filter (fun E : T.Active → Prop => ∃ x, P v x ∧ A v x = E)
    have h : S.Nonempty := by
      obtain ⟨x,hx⟩ := ex v
      exact ⟨A v x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩⟩
    obtain ⟨E,mem,top⟩ := Finset.exists_max_image S (mass T.wt) h
    obtain ⟨x,hx,rfl⟩ := (Finset.mem_filter.mp mem).2
    exact ⟨x,hx,fun y hy => top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,rfl⟩)⟩
  choose b ok bound using best
  exact ⟨fun v => mass T.wt (A v (b v)),all b ok,bound⟩

theorem cap_width {m d : ℕ} (hm : 0 < m) (le : 2*m ≤ d) (v : PrimeOf Ground) :
    width v d ≤ (m:ℝ)⁻¹/2 := by
  have two := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have b : 2*m ≤ (Ideal.absNorm v.asIdeal)^d :=
    le.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two d))
  rw [width,show (m:ℝ)⁻¹/2 = (2*m:ℝ)⁻¹ by ring]
  exact inv_anti₀ (by positivity) (by exact_mod_cast b)

theorem displacement {m d n : ℕ} {x y : Pt Ground} {v : PrimeOf Ground}
    (hm : 0 < m) (le : 2*m ≤ d)
    (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) (near : closePt v d y x) :
    sec y - sec x ∈ box true (.inr v) (n+1) ((m:ℝ)⁻¹/2) := by
  refine mem_box.mpr ⟨0,y.1-x.1,y.2-x.2,?_,fun _ => rfl,by rw [map_zero]; exact opSet_zero _ _,
    by rw [map_sub]; exact opSet_sub hy.1 hx.1,by rw [map_sub]; exact opSet_sub hy.2 hx.2,
    by rw [map_zero]; positivity,near.1.trans (cap_width hm le v),near.2.trans (cap_width hm le v)⟩
  simp only [poly,sec,RationalSections.LabelHeight.lin,map_zero,map_sub]
  ring

#print axioms maximize
end ConcreteF.Windows.Observe
