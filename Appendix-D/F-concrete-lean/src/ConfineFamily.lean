import ConfineWindow

/-!
# Combining the possible names of a confined line

The test bound includes every precision offer before an active row
is inspected. Only the actual finite list of candidate point tuples
affects the loss. A tuple that does not occur is allowed at zero cost.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.TriEnergy
open ConcreteF.TriEnergy.Residual.FixedField (sites sites_mono)
open ConcreteF.JointWindow (UnitVector)
noncomputable section
namespace ConcreteF.Confine
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.dimD ConcreteF.primeP

variable {T : Table Ground} {o h : RatFunc Ground} {u n d A B : ℕ} {β η : ℝ}
    {I : Type} {W : I → T.Active → Prop}

def WitnessFor (T : Table Ground) (F : T.Active → Prop) (u c d : ℕ) (β η : ℝ)
    (o h : RatFunc Ground) :=
  ∃ f : T.Point → ℝ, UnitVector T f ∧ Joint T f (sites c) (c:ℝ)⁻¹ u d η o h ∧
      mass T.wt (fun i => F i ∧ f (row T T.core i) < finalLevel β) ≤ 6*β

theorem WitnessFor.mono {F : T.Active → Prop} {b e : ℕ}
    (work : WitnessFor T F u b d β η o h) (big : primeP ≤ b) (le : b ≤ B) (ed : e ≤ d) :
    WitnessFor T F u B e β η o h := by
  obtain ⟨f,g,v,l⟩ := work
  have sub := sites_mono le
  have wd := WordEst.inv_mono (Windows.Regular.p100 big) le
  exact ⟨f,g,fun x mx lx => ⟨(v x mx lx).1.weaken sub wd ed le_rfl,
    fun y my ly => ((v x mx lx).2 y my ly).weaken sub wd ed le_rfl⟩,l⟩

theorem one_choice (K : Size) {F : T.Active → Prop}
    (spec : (∃ j, F j) → ∃ y z, Nonempty (Data T F u n o h y z))
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 7 K A ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ K r ≤ H 7 K A ∧ WitnessFor T F u r (K r) β η o h := by
  by_cases good : ∃ j, F j
  · obtain ⟨y,z,⟨a⟩⟩ := spec good
    have hi : H 6 K (E A) ≤ H 7 K A :=
      ((H 6 K).mono (Pencil.E_size K 6 A)).trans (Pencil.twice_size K 6 A)
    obtain ⟨r,ar,kr,w⟩ := joint K a big low hb ht he he1 test ex (hi.trans lim) cap
    exact ⟨r,ar,kr.trans hi,w⟩
  have ap := (WordEst.inv_pos_of ((Windows.Regular.p100 big).trans
    ((Nat.le_add_right _ 5).trans low)))
  have en := (ap.trans_le he).le
  refine ⟨A,le_rfl,pays_call (H 7) K A,0,Pencil.unit_zero _,?_,?_⟩
  · have fixed (z : Posn Ground) : rootNorm T (shift T z 0 - 0) ≤ η := by
      rw [shift_zero,sub_zero,rootNorm_zero]; exact en
    exact fun _ _ _ => ⟨fun _ _ => fixed _,fun _ _ _ _ _ => fixed _⟩
  simp only [mass,not_exists.mp good,false_and,flag_false not_false,mul_zero,Finset.sum_const_zero]
  exact mul_nonneg (by norm_num) (ap.trans_le hb).le

def bundle (K : Size) (j : ℕ) := repeatFn (H 7).run j K

theorem list_choice (K : Size) (L : List I)
    (spec : ∀ i, (∃ j, W i j) → ∃ y z, Nonempty (Data T (W i) u n o h y z))
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : bundle K L.length A ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ K r ≤ bundle K L.length A ∧
      ∀ i ∈ L, WitnessFor T (W i) u r (K r) β η o h := by
  induction L generalizing A with
  | nil => exact ⟨A,le_rfl,le_rfl,by simp⟩
  | cons j L ih =>
    obtain ⟨a,pa,cost,head⟩ := one_choice (bundle K L.length) (spec j)
      big low hb ht he he1 test ex lim cap
    have min := ((Nat.le_add_right _ 5).trans low).trans pa
    have ord := WordEst.inv_mono ((Windows.Regular.p100 big).trans
      ((Nat.le_add_right _ 5).trans low)) pa
    obtain ⟨b,ab,kb,hb⟩ := ih (low.trans pa) (ord.trans hb) (ord.trans he) (cost.trans lim)
    refine ⟨b,pa.trans ab,kb.trans cost,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · exact head.mono (big.trans min) ab kb
    exact hb i mem

variable [Fintype I]

theorem all_choices (K : Size)
    (spec : ∀ i, (∃ j, W i j) → ∃ y z, Nonempty (Data T (W i) u n o h y z))
    (big : primeP ≤ u) (low : u+5 ≤ A)
    (hb : (A:ℝ)⁻¹ ≤ β) (ht : β ≤ 1) (he : (A:ℝ)⁻¹ ≤ η) (he1 : η ≤ 1)
    (few : Fintype.card I ≤ count A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 8 K A ≤ n) (cap : n ≤ d) :
    ∃ r, A ≤ r ∧ K r ≤ H 8 K A ∧ ∀ i, WitnessFor T (W i) u r (K r) β η o h := by
  let L := (Finset.univ : Finset I).toList
  have length : L.length ≤ count A := by simpa [L] using few
  have price : bundle K L.length A ≤ H 8 K A :=
    repeat_level (H 7) (srefl _) length A
  obtain ⟨r,ar,kr,got⟩ := list_choice K L spec big low hb ht he he1 test ex (price.trans lim) cap
  exact ⟨r,ar,kr.trans price,fun i => got i (by simp [L])⟩

#print axioms one_choice
#print axioms list_choice
#print axioms all_choices
end ConcreteF.Confine
