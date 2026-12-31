import ReturnSimultaneous

/-! Choose the global affine family first and keep the depth needed by all subsequent observations. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.SecondChart (Good Bdd sec gT)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open ExplicitCurve (E H P Size)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1250000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Horizontal
variable {T : Table Ground} {p u b s r w x n d v j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {F : Face}
    {a y c : Pt Ground} {h : Good a y c} {K : Size}


def levelAt (u : ℕ) := advance2 (matchSeed u)

theorem common_width (core : Nested T) (big : primeP ≤ p) (pu : p+18 ≤ u)
    (low : jump 1100 u ≤ b)
    (h : Good a y c) (ha : Bdd omegaK p a) (hy : Bdd omegaK p y) (hc : Bdd omegaK p c)
    (K : Size) (room : H 1290 K b ≤ actionDepth) :
    ∃ r, b ≤ r ∧ K r ≤ H 1290 K b ∧
      simultaneous T (onFace T p (gT h)) ⟨a,y,c,h⟩ r r (K r)
        (loss (levelAt u)) (486*loss u) (4*loss b) := by
  have bill : rise K 1285 (payStart b) ≤ H 1290 K b := by
    rw [←rise_eq K 1290]
    exact rise_after K (by decide) (by decide : 400 < 1290)
  have cap := bill.trans room
  have hi := big.trans (by omega : p ≤ u)
  have ub := ((jump 1100).grows _).trans low
  have hb := hi.trans ub
  have bs : b ≤ payStart b := (jump 400).grows _
  have us := ub.trans bs
  have low' := (jump_order (by decide : 1010 ≤ 1100) _).trans (low.trans bs)
  obtain ⟨v,sv,kv,⟨base⟩⟩ := start_affine (j:=25) K core.env big (by omega : p ≤ u) low' cap
  have early := ((jump 5).grows _).trans sv
  have bv := bs.trans early
  have small := (SecondChart.small_gT h ha hy hc).mono
    ((by omega : p+5 ≤ u).trans (us.trans (((rise K 1285).grows _).trans cap)))
  have late := (jump_order (by decide : 1011 ≤ 1100) _).trans (low.trans bv)
  have depth := (after_price K v).trans (rise_order K (by decide : 1271 ≤ 1275) v)
  have paid := kv.trans cap
  obtain ⟨s,vs,ks,⟨z⟩⟩ := trio (core.change _ small) big (by omega) late (afterChart K)
    (depth.trans paid)
  have bottom := (E.grows _).trans ((E.grows _).trans vs)
  have level : jump 1010 (matchSeed u) ≤ b := (jump_comp (by decide : 1010 < 1100)
    (by decide : 610 < 1100)).trans low
  have ev : payTwo b ≤ jump 5 (payStart b) :=
    (jump_order (by decide : 10 ≤ 400) b).trans ((jump 5).grows _)
  have hp := hb.trans ((jump 10).grows _)
  obtain ⟨r,sr,kr,ans⟩ := simultaneous_from_trio core.env.charts big pu level early bottom h ha hy hc
    z base (pos (hp.trans ev)).le (WordEst.inv_mono (p100 hp) ev) (ks.trans depth) paid
  have br := bv.trans (bottom.trans sr)
  exact ⟨r,br,kr.trans (kv.trans bill),ans.later (hb.trans br) sr le_rfl le_rfl⟩

#print axioms common_width
end ConcreteF.Windows.Observe

