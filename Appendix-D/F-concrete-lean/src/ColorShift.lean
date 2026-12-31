import ColorPoint
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical ConcreteF.TriEnergy ConcreteF.Motions ConcreteF.SecondChart ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.TriEnergy.Positive (pad_in)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.Windows.Regular (Tags highLevel initialRate)
open ConcreteF.LinearChild (loss pos)
open ExplicitCurve (E P)
noncomputable section
namespace ConcreteF.Windows
set_option maxHeartbeats 1050000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
namespace Colors
variable {T : Table Ground} {p r i j n : ℕ} {V : Type} [Fintype V]
  {π : V → PrimeOf Ground} {A : V → T.Active → Prop} {x y z : Pt Ground}

def shift (z x : Pt Ground) := translation (sec z - sec x)

theorem shifted : shift z x (sec y) = sec (z + (y-x)) := by
  simp only [shift,translation_apply,sec,lin,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,map_add,map_sub]
  ring

theorem shifted_bdd (hz : Bdd omegaK n z) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y) :
    Bdd omegaK (n+2) (z+(y-x)) := by
  simp only [Bdd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,map_add,map_sub]
  exact ⟨opSet_add (opSet_mono _ (Nat.le_succ _) hz.1) (opSet_sub hy.1 hx.1),
    opSet_add (opSet_mono _ (Nat.le_succ _) hz.2) (opSet_sub hy.2 hx.2)⟩

theorem shifted_close {v : PrimeOf Ground} {d : ℕ} (c : closePt v d x y) :
    closePt v d (z+(y-x)) z := by
  simp only [closePt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left]
  rw [← neg_sub x.1 y.1,← neg_sub x.2 y.2,AbsoluteValue.map_neg,AbsoluteValue.map_neg]
  exact c

theorem shifted_colors (hz : Bdd omegaK n z) (hx : Bdd omegaK n x)
    {u : T.Active} (safe : u.1.val ∈ T.safeOut omegaK (n+3)) :
    T.colors (T.shuffle (shift z x) u) (sec (z+(y-x))) = T.colors u (sec y) := by
  have sm : small omegaK (n+3) (shift z x) := small_translation (opSet_sub hz.sec_mem hx.sec_mem)
  rw [T.shuffle_colors sm safe,← shifted]
  exact congrArg (T.colors u) ((shift z x).symm_apply_apply _)

theorem transfer (a : ActiveControl T p r i j π A) (pr : p ≤ r)
    (pn : p ≤ n) (late : n+2 ≤ jump j a.atTime) (v : V)
    (hz : z ∈ points p) (hx : Bdd omegaK n x) (hy : Bdd omegaK n y)
    (c : closePt (π v) (a.d v) x y) {B : T.Active → Prop} {e : ℝ}
    (bad : mass T.wt (fun u => B u ∧ ¬(u.1.val ∈ T.safeOut omegaK (n+3) ∧
      A v (T.shuffle (shift z x) u))) ≤ e) :
    mass T.wt (fun u => B u ∧ T.colors u (sec x) ≠ 0 ∧
      T.colors u (sec y) ≠ T.colors u (sec x)) ≤ e + a.error v := by
  have sz := ((mem_points _).mp hz).mono pn
  have cmp := a.point pr v hz ((shifted_bdd sz hx hy).mono late) (shifted_close c)
  rw [← T.shuffle_mass (shift z x)] at cmp
  refine le_trans (mass_mono T.wt_nn ?_) (mass_or T.wt_nn bad cmp)
  rintro u ⟨hu,nz,ne⟩
  by_cases g : u.1.val ∈ T.safeOut omegaK (n+3) ∧ A v (T.shuffle (shift z x) u)
  · have eq := shifted_colors (y:=x) sz hx g.1
    rw [sub_self,add_zero] at eq
    refine Or.inr ⟨g.2,?_,?_⟩
    · rwa [eq]
    rwa [shifted_colors sz hx g.1,eq]
  exact Or.inl ⟨hu,g⟩

#print axioms transfer
end Colors
end ConcreteF.Windows
