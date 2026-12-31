import ConfineEnergyEmbed

/-! # Extension by zero, preserving every scalar average and norm -/
open scoped Classical
open ConcreteF.TriEnergy ConcreteF.TriEnergy.Tree ConcreteF.TwoCenter
noncomputable section
namespace ConcreteF.Confine.Embedding

variable {k : Type*} [Field k] {x : RatFunc k} (a : Embedding x) (T : Table k)

def embed (i : T.Point) : T.Point := (a.map i.1,i.2)

theorem embed_inj : Function.Injective (a.embed T) :=
  fun _ _ e => Prod.ext (a.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2

def lift (f : T.Point → ℝ) : T.Point → ℝ :=
  Function.extend (a.embed T) f 0

theorem here (f : T.Point → ℝ) (i : T.Point) : a.lift T f (a.embed T i) = f i :=
  (a.embed_inj T).extend_apply f 0 i

theorem away (f : T.Point → ℝ) (i : T.Point) (h : i ∉ Set.range (a.embed T)) :
    a.lift T f i = 0 := Function.extend_apply' (f := a.embed T) f (0 : T.Point → ℝ) i h

theorem finite {f : T.Point → ℝ} (hf : FiniteVec T f) : FiniteVec T (a.lift T f) := by
  refine (Set.Finite.image (a.embed T) hf).subset ?_
  intro i hi
  by_cases h : i ∈ Set.range (a.embed T)
  · obtain ⟨j,rfl⟩ := h
    exact ⟨j,fun t => hi ((a.here T f j).trans t),rfl⟩
  exact (hi (a.away T f i h)).elim

theorem norm (f : T.Point → ℝ) : sqNorm T (a.lift T f) = sqNorm T f := by
  let g := fun i => T.vol i * (a.lift T f i)^2
  have support : Function.support g ⊆ Set.range (a.embed T) := by
    intro i hi
    by_contra h
    apply hi
    simp [g,a.away T f i h]
  rw [sqNorm, ← (a.embed_inj T).tsum_eq support]
  simp only [g,here]
  rfl

theorem act_point (r : kˣ) (i : T.Point) :
    a.embed T (T.act (dilHom x r) i) = T.act (rowHom 0 0 r) (a.embed T i) :=
  Prod.ext (a.equiv r i.1) rfl

theorem moves (r : kˣ) (f : T.Point → ℝ) :
    shift T (rowOp 0 0 r) (a.lift T f) =
      a.lift T (shift T (dilation x r) f) := by
  funext i
  change a.lift T f (T.act (rowHom 0 0 r)⁻¹ i) =
    a.lift T (shift T (dilHom x r) f) i
  rw [← map_inv]
  by_cases h : i ∈ Set.range (a.embed T)
  · obtain ⟨j,rfl⟩ := h
    rw [← act_point,here,here,shift,map_inv]
  have out : T.act (rowHom 0 0 r⁻¹) i ∉ Set.range (a.embed T) := by
    rintro ⟨j,e⟩
    apply h
    refine ⟨T.act (dilHom x r) j,?_⟩
    rw [act_point,e,map_inv,← Equiv.Perm.mul_apply,← T.act_mul,mul_inv_cancel,T.act_one]
    rfl
  rw [away _ _ _ _ out,away _ _ _ _ h]

theorem lift_zero : a.lift T 0 = 0 := by
  funext i
  by_cases h : i ∈ Set.range (a.embed T)
  · obtain ⟨j,rfl⟩ := h
    rw [here]
    rfl
  exact a.away T _ _ h

theorem scales (r : k) (f : T.Point → ℝ) :
    dilate T 0 0 r (a.lift T f) = a.lift T (act T x r f) := by
  by_cases h : r = 0
  · rw [dilate,dif_pos h,act,dif_pos h,lift_zero]
  rw [dilate,dif_neg h,act,dif_neg h,moves]

variable {A : Type*} [Fintype A]

theorem average (q : A → ℝ) (F : A → T.Point → ℝ) :
    mix T q (fun i => a.lift T (F i)) = a.lift T (mix T q F) := by
  funext i
  by_cases h : i ∈ Set.range (a.embed T)
  · obtain ⟨j,rfl⟩ := h
    rw [here]
    simp only [mix,here]
  rw [away _ _ _ _ h]
  simp [mix,Final.wgt,a.away T _ _ h]

theorem shift_norm (q : A → ℝ) (r : A → kˣ) (f : T.Point → ℝ) :
    sqNorm T (mix T q (fun i => shift T (rowOp 0 0 (r i)) (a.lift T f))) =
    sqNorm T (mix T q (fun i => shift T (dilation x (r i)) f)) := by
  simp only [moves,average,norm]

theorem energy_eq (q : A → ℝ) (r : A → k) (f : T.Point → ℝ) :
    pairEnergy T q r 0 0 (a.lift T f) = Confine.energy T q r x f := by
  simp only [pairEnergy,Confine.energy,scales,average,norm]

#print axioms energy_eq
#print axioms shift_norm
end ConcreteF.Confine.Embedding
