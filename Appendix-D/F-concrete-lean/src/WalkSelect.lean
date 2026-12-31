import WalkFamily

/-! Use the common constant direction to retain the designated complex place for both shifts. -/
open scoped Classical NumberField
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.Physical
open ConcreteF.TriEnergy.Positive (Family)
open ConcreteF.TriEnergy.Signed (atCore)
open ConcreteF.TriEnergy.Residual.FixedField (sites)
open ConcreteF.LinearChild (loss pos top)
open ConcreteF.Pencil (frame frameRow frame_colors frame_mass)
open RationalSections.Localization (AllPlaces placeNorm)
open RationalSections.Compactness (Paint)
open ExplicitCurve (E H P Size)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Arch.Walk
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}
variable {a e z h s₀ : ℚ}
open NumberField ConcreteF.CRT ConcreteF.Windows.Arch.Dom
variable {D L M N : ℕ} {i : ℤ}

open scoped BigOperators
variable {k : ℚ} {z₀ : Pair} {m' : ℕ}

variable {f g : ℚ} {χ : R → Fin 4} {Z : Finset ℚ}
variable {l S : ℕ}
open Mesh
open RationalSections.LabelHeight (runs lin sub_const)
open ConcreteF.SecondChart (sec timesX)
variable {c₀ c₁ : ℚ} {U V : Dom.Pair}
open JointWindow (Across)

structure Joint (T : Table Ground) (A : T.Active → Prop) (s c : ℚ)
    (u r w : ℕ) (ν : InfinitePlace Ground) where
  f : T.Point → ℝ
  finite : FiniteVec T f
  norm : rootNorm T f ≤ 1
  axis : Across T f (Row.motion 1) {Sum.inl ν} (loss w) (jump 3000 w) (loss r)
  pole : Across T f (Row.motion (Walk.poleDir s c)) {Sum.inl ν} (loss w) (jump 3000 w) (loss r)
  miss : mass T.wt (fun i => A i ∧ atCore T f i < poleLevel u) ≤ 4*loss u

theorem obtain_joint (core : Nested T) (big : primeP ≤ x) (xu : seed x ≤ u)
    (low : jump 1011 u ≤ b) (br : b ≤ r) (room : jump 5000 r ≤ n) (paid : n ≤ actionDepth)
    (a : Call T x (baseShift 0) r n (commonLevel (seed x)) (45*loss (seed x)) (2*loss b))
    (hm : small omegaK u (chartOf s₀ c₀))
    (on : ∀ i, A i → childAt T x i) (cover : ∀ i, A i → a.covered ν i)
    (weak : ∀ i, A i → Weak (plane u) (T.colors i ∘ chartOf s₀ c₀)) :
    ∃ w, r ≤ w ∧ jump 3000 w ≤ jump 4110 r ∧ Nonempty (Joint T A s₀ c₀ u r w ν) := by
  have hi : primeP ≤ seed x := big.trans ((jump 40).grows _)
  have hu := hi.trans xu
  have hq : primeP ≤ matchAt u := hu.trans ((jump 600).grows _)
  have hb := hu.trans (((jump 1011).grows _).trans low)
  have hr := hb.trans br
  have lim := (jump_order (by decide : 4110 ≤ 5000) r).trans room
  obtain ⟨w,rw,kw,⟨f⟩⟩ := double_family core hu (low.trans br) hm (lim.trans paid) weak
  obtain ⟨qb,rate,lev,inv⟩ := call_rate hu low
  have ww := ((jump 3000).grows _).trans kw
  have old : E (E w) ≤ n := (Price.budget (E_le_jump 0 w)).trans
    (((jump 1).mono ww).trans ((jump_comp (by decide : 1 < 5000) (by decide)).trans room))
  have dep : E (E w) ≤ jump 3000 w :=
    (Price.budget (E_le_jump 0 w)).trans (jump_order (by decide) _)
  have fee : loss r ≤ initialRate (matchAt u) :=
    WordEst.inv_mono (p100 (hq.trans ((jump 1000).grows _))) (qb.trans br)
  have nn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos hb).le
  have first := pad_move rw hr rw old nn rate (a.constant nn)
  have second : placed T 1 w (E (E w)) w (initialRate (matchAt u)) f.f :=
    Family.relax T f.axis (pos hr).le fee (fun _ => Signed.add_mono _ _ dep
      (primeP_prime.pos.trans_le (hr.trans rw)) le_rfl)
  have cmp := color_conflict core.env.charts.core hq (qb.trans (br.trans rw))
    (ww.trans (lim.trans paid)) first second
  have h1 : commonLevel u ≤ commonLevel (seed x) := WordEst.inv_mono
    (p100 (hi.trans (((jump 585).grows _).trans (E.grows _)))) (E.mono ((jump 585).mono xu))
  have h2 : highLevel (matchAt u) ≤ poleLevel u :=
    WordEst.inv_mono (p100 (hu.trans (((jump 29).grows _).trans ((jump 200).grows _))))
      ((jump 200).mono (jump_order (by decide : 29 ≤ 600) _))
  have xq := ((jump 40).grows x).trans (xu.trans ((jump 600).grows _))
  refine ⟨w,rw,kw,⟨⟨_,f.axis.finite _,family_norm f.axis _,placed_arch f.axis (pos hr).le ν,
    placed_arch f.pole (pos hr).le ν,?_⟩⟩⟩
  refine (mass_mono T.wt_nn ?_).trans ((mass_or T.wt_nn f.miss cmp).trans (by linarith only [inv]))
  rintro i ⟨e,no⟩
  by_cases yes : ∃ k, poleLevel u ≤ atCore T (f.f k) i
  · obtain ⟨k,hit⟩ := yes
    refine Or.inr ⟨(on _ e).2.mono (plane_mono xq),siteMap rw (idx r ν),k,?_,?_,h2.trans hit⟩
    · intro eq
      have t : idx w ν = k := eq
      exact no.not_ge (t.symm ▸ hit)
    rw [Positive.pad_in]
    exact lev.trans (h1.trans (cover _ e 0))
  exact .inl ⟨e,yes⟩

#print axioms obtain_joint
end ConcreteF.Windows.Arch.Walk

