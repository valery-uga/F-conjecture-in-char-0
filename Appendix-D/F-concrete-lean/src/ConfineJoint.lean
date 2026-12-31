import SupportSeed

/-!
# Passing from two centers on a line to all short centers

Each shift and each change of center requires a scalar quotient whose
depth is bounded directly from four rational labels. No choice of an
isomorphism between the geometrical line and the field is needed.
-/
open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open ConcreteF.TriEnergy.Signed (Places allMul addWin)
open ConcreteF.TriEnergy.Tree (pairWeight pairWeight_law)
open ConcreteF.JointWindow (UnitVector Across Near)
open ConcreteF.TwoCenter (dilation dilation_apply)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 850000
set_option maxRecDepth 4300
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

variable {T : Table Ground} {S : Places} {d D : ℕ} {v η : ℝ}
    {o h a b x y : RatFunc Ground} {f : T.Point → ℝ}

def Joint (T : Table Ground) (f : T.Point → ℝ) (S : Places) (v : ℝ)
    (d D : ℕ) (η : ℝ) (o h : RatFunc Ground) :=
  ∀ x ∈ opSet omegaK d, runs o h x →
    Near T f (dilation x) S v D η ∧
    ∀ y ∈ opSet omegaK d, runs o h y → Across T f (Row.motion (y-x)) S v D η

theorem coefficient (mx : x ∈ opSet omegaK d) (my : y ∈ opSet omegaK d)
    (ma : a ∈ opSet omegaK d) (mb : b ∈ opSet omegaK d) (ne : a ≠ b)
    (la : runs o h a) (lb : runs o h b) (lx : runs o h x) (ly : runs o h y) :
    ∃ c : Ground, RatFunc.C c ∈ opSet omegaK (d+4) ∧ y-x = RatFunc.C c * (b-a) := by
  obtain ⟨p,hp⟩ := (same_run la lb ne x).mp lx
  obtain ⟨q,hq⟩ := (same_run la lb ne y).mp ly
  have eq : y-x = RatFunc.C (q-p) * (b-a) := by rw [hq,hp,map_sub]; ring
  refine ⟨q-p,?_,eq⟩
  have f := opSet_div (opSet_sub my mx) (opSet_sub mb ma)
  rw [eq,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne.symm)] at f
  exact opSet_mono _ (by omega) f

theorem scale_motion (t c : Ground) (a b : RatFunc Ground) :
    Row.motion (RatFunc.C c * (b-a)) t = Row.motion (b-a) (t*c) := by
  rw [Row.motion,Row.motion,map_mul,mul_assoc]

theorem change_center (x a : RatFunc Ground) (r : Groundˣ) :
    dilation x r = Row.motion (x-a) (1-r.val) * dilation a r := by
  ext1 R
  simp only [Equiv.Perm.mul_apply,dilation_apply,Row.motion,translation_apply,map_sub,map_one]
  ring

theorem on_line (big : primeP ≤ d) (room : d+5 ≤ D) (pos : 0 ≤ v) (nn : 0 ≤ η)
    (ma : a ∈ opSet omegaK d) (mb : b ∈ opSet omegaK d) (ne : a ≠ b)
    (la : runs o h a) (lb : runs o h b)
    (hf : UnitVector T f) (dil : Near T f (dilation b) S v (D+2) (η/2))
    (tr : Across T f (Row.motion (b-a)) S v (D+2) (η/2)) :
    Joint T f S (TriEnergy.Pencil.shrink d v) d D η o h := by
  intro x mx lx
  constructor
  · intro r hr
    obtain ⟨c,small,eq⟩ := coefficient mb mx ma mb ne la lb lb lx
    obtain ⟨rp,test⟩ := TriEnergy.Pencil.adjust_mul pos hr
    have p := TriEnergy.Pencil.shift_parameter big (room.trans (Nat.le_succ _)) small test
    rw [change_center x b,eq,scale_motion]
    exact (TriEnergy.Pencil.product_drift hf.finite (tr _ p) (dil _ rp)).trans_eq (by ring)
  intro y my ly r hr
  obtain ⟨c,small,eq⟩ := coefficient mx my ma mb ne la lb lx ly
  have p := TriEnergy.Pencil.shift_parameter big room small hr
  rw [eq,scale_motion]
  exact (tr _ (TriEnergy.Pencil.add_enlarge (Nat.le_succ _) p)).trans (by linarith)

variable {F : Fin 2 → T.Point → ℝ}

theorem unit_pair (hv : ∀ i, UnitVector T (F i)) : UnitVector T (mix T pairWeight F) :=
  ⟨finiteVec_mix T _ (fun i => (hv i).finite),mix_nn T pairWeight_law (fun i => (hv i).nn),
    fun j => pairWeight_law.le fun i => (hv i).upper j,
    (rootNorm_mix_le T pairWeight_law (fun i => (hv i).finite)).trans
      (pairWeight_law.le fun i => (hv i).norm)⟩

theorem half_point (hv : ∀ i, UnitVector T (F i)) (i : Fin 2) (x : T.Point) :
    F i x / 2 ≤ mix T pairWeight F x := by
  have l := Finset.single_le_sum (f:=fun j => pairWeight j * F j x)
    (fun j _ => mul_nonneg (pairWeight_law.nn _) ((hv j).nn x)) (Finset.mem_univ i)
  change F i x / 2 ≤ ∑ j, pairWeight j * F j x
  exact le_trans (le_of_eq (by unfold pairWeight; ring)) l

theorem mix_drift (hf : ∀ i, UnitVector T (F i))
    (z : Posn Ground) (step : ∀ i, rootNorm T (shift T z (F i)-F i) ≤ η) :
    rootNorm T (shift T z (mix T pairWeight F)-mix T pairWeight F) ≤ η := by
  rw [shift_mix,←mix_sub]
  exact (rootNorm_mix_le T pairWeight_law (fun i => ((hf i).finite.shift z).sub
    (hf i).finite)).trans (pairWeight_law.le step)

theorem near_pair (hf : ∀ i, UnitVector T (F i))
    {act : Groundˣ → Posn Ground} (h : ∀ i, Near T (F i) act S v d η) :
    Near T (mix T pairWeight F) act S v d η :=
  fun _ ha => mix_drift hf _ fun i => h i _ ha

theorem joint_pair (hf : ∀ i, UnitVector T (F i))
    (h : ∀ i, Joint T (F i) S v d D η o b) :
    Joint T (mix T pairWeight F) S v d D η o b :=
  fun x mx lx => ⟨near_pair hf fun i => (h i x mx lx).1,fun y my ly _ ha =>
    mix_drift hf _ fun i => (h i x mx lx).2 y my ly _ ha⟩

#print axioms on_line
#print axioms half_point
#print axioms joint_pair
end ConcreteF.Confine
