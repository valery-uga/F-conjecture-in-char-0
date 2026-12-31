import ColorBoundary
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (Family conflict pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.LinearChild (loss pos top)
open ExplicitCurve (H E P Size)
noncomputable section
namespace ConcreteF.Windows.Colors
set_option maxHeartbeats 1000000
set_option maxRecDepth 4700
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular
variable {T : Table Ground} {p r j i n : ℕ} {V : Type} [Fintype V]
    {π : V → PrimeOf Ground} {A : V → T.Active → Prop} {x z : Pt Ground}

theorem survive (a : ActiveControl T p r i j π A) (v : V)
    (pn : p ≤ n) (late : n+2 ≤ jump j a.atTime)
    (room : n+3 ≤ actionDepth) (hx : Bdd omegaK n x) (hz : Bdd omegaK n z)
    (near : closePt (π v) (a.d v) x z) :
    mass T.wt (fun u => A v u ∧ Cert (plane p) (T.colors u) ∧
      u.1.val ∈ T.safeOut omegaK actionDepth ∧
      ¬ Cert (plane p) (T.colors (T.shuffle (shift z x) u))) ≤ a.error v := by
  let b := fun t : Pt Ground => t+(x-z)
  have hb (t) (ht : t ∈ points p) : Bdd omegaK (jump j a.atTime) (b t) :=
    (shifted_bdd (((mem_points _).mp ht).mono pn) hz hx).mono late
  have hc (t) (_ : t ∈ points p) : closePt (π v) (a.d v) (b t) t := by
    simpa only [b,closePt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      add_sub_cancel_left] using near
  refine (mass_mono T.wt_nn ?_).trans (a.move v b hb hc)
  rintro u ⟨hu,cert,safe,no⟩
  refine ⟨hu,?_⟩
  by_contra none
  apply no
  refine ⟨_,cert.chosen.congr ?_⟩
  intro k
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp (cert.chosen.mem k)
  have nz : T.colors u (sec t) ≠ 0 := by
    rw [eq,cert.chosen.color k]
    exact Fin.succ_ne_zero _
  have same : T.colors u (sec (b t)) = T.colors u (sec t) :=
    of_not_not (fun ne => none ⟨t,ht,nz,ne⟩)
  have sm : small omegaK actionDepth (shift z x) :=
    (small_translation (opSet_sub hz.sec_mem hx.sec_mem)).mono room
  have inv : (shift z x)⁻¹ (sec t) = sec (b t) := by
    apply (shift z x).injective
    refine ((shift z x).apply_symm_apply (sec t)).trans ?_
    simp only [b,shift,translation_apply,sec,lin,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,map_add,map_sub]
    ring
  rw [← eq,T.shuffle_colors sm safe,inv,same]

#print axioms survive
end ConcreteF.Windows.Colors
