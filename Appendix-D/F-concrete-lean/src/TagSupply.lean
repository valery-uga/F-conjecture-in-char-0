import TagOffer

/-! A synchronized first offer and the common constant-translation family. -/
open scoped Classical NumberField
open NumberField RationalSections RationalSections.Localization
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Positive
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_arch sites_fin)
open ConcreteF.TriEnergy.Signed (moveConst atCore)
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Windows.Initial
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {T : Table Ground} {x : ℕ} (o : Offer T x)

def Synced := ∀ i, o.w i = o.w 0

theorem synced_motion (h : Synced o) :
    Family T (joint o) (singles moveConst (sites o.s) (jump 620000 (o.w 0)) (o.w 0))
      (tolerance x) := by
  have eq : narrowest o = o.w 0 := by rw [narrowest,h 1,max_self]
  have w := joint_motion o (n := jump 620000 (o.w 0)) (fun i => by rw [h i])
  rwa [eq] at w

theorem joint_cap (v : ↥(sites o.s)) (p : T.Point) : joint o v p ≤ 1 := by
  change (1/2:ℝ)*(o.y 0 v p + o.y 1 v p) ≤ 1
  linarith only [o.value 0 v p,o.value 1 v p]

theorem joint_covers : mass T.wt (fun i => childAt T x i ∧
    ¬∃ v, jointLevel x ≤ atCore T (joint o v) i) ≤ 4*loss := by
  refine (mass_mono T.wt_nn ?_).trans o.cover
  rintro i ⟨a,b⟩
  exact ⟨a,fun ⟨j,v,h⟩ => b ⟨v,joint_seen o (i:=j) h⟩⟩

theorem joint_level (hx : Outer x) :
    0 < jointLevel x ∧ jointLevel x ≤ 1 ∧
    ((jump 3 x:ℕ):ℝ)⁻¹ ≤ jointLevel x := by
  obtain ⟨p,t,v⟩ := level hx
  unfold jointLevel
  refine ⟨by positivity,by linarith only [t],?_⟩
  have big := hx.large.trans ((E.grows x).trans (P.grows _))
  have sz := Regular.p100 big
  have z : P (E x) ≤ jump 1 x :=
    (P.mono (E_le_jump 0 x)).trans ((P_le_jump 0 _).trans (jump_twice _ _))
  have u : 2*P (E x) ≤ jump 3 x :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ 10*P (E x))).trans
      ((WordEst.extra sz).trans ((P.mono z).trans
        ((P_le_jump 0 _).trans (jump_comp (by decide) (by decide)))))
  have a : (0:ℝ) < P (E x) := Nat.cast_pos.mpr (by omega)
  have b : (0:ℝ) < jump 3 x := Nat.cast_pos.mpr (by omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 2))
  rw [←one_div,←one_div]
  field_simp
  rw [mul_comm] at u
  exact_mod_cast u

end ConcreteF.Windows.Initial

namespace ConcreteF.Windows
def SyncedProblem :=
  ∀ (T : Table Ground) (core : Core T) (x : ℕ) (hx : Outer x) (o : Initial.Offer T x),
    Initial.Synced o → Nonempty (Initial.PlaceWork core hx o)

theorem positive_of_synced (h : SyncedProblem) : checkProposed = true := by
  apply positive_of_witnesses
  intro T core x hx
  obtain ⟨o,ho⟩ := Initial.common_offer core hx
  obtain ⟨r⟩ := h T core x hx o ho
  refine ⟨Initial.build o core hx r.complex r.congruence,?_⟩
  intro y hy
  obtain ⟨b,hb⟩ := r.later y hy
  exact ⟨b,hb.support core⟩

#print axioms Initial.synced_motion
#print axioms Initial.joint_level
#print axioms positive_of_synced
end ConcreteF.Windows
