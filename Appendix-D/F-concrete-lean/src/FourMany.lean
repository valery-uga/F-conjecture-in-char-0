import FourOne

/-! Use the iteration budget once for the whole list, retaining the observations for each good face. -/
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

open LinearChild (Menu good active short)
variable {k : Menu p} {ok : good k}


theorem face_list (core : Nested T) (big : primeP ≤ p) (pr : p ≤ r)
    (K : Size) (l : List (Menu p)) (low : observationStart r ≤ b)
    (room : Bill 1290 K l.length b ≤ actionDepth) :
    ∃ x, b ≤ x ∧ K x ≤ Bill 1290 K l.length b ∧
      ∀ m ∈ l, ∀ ok : good m, FourAt T p x (K x) m ok := by
  induction l generalizing b with
  | nil => exact ⟨b,le_rfl,le_rfl,by simp⟩
  | cons k l ih =>
    by_cases h : good k
    · obtain ⟨y,by',ky,hk⟩ := one_face core big pr low k h (Bill 1290 K l.length) room
      obtain ⟨x,yx,kx,other⟩ := ih (low.trans by') (ky.trans room)
      refine ⟨x,by'.trans yx,kx.trans ky,?_⟩
      intro m hm ok
      rcases List.mem_cons.mp hm with rfl|e
      · have high := (big.trans pr).trans (((jump 1120).grows _).trans (low.trans by'))
        exact simultaneous.later hk high le_rfl yx kx
      exact other m e ok
    have a := ExplicitCurve.pays_call (H 1290) (Bill 1290 K l.length) b
    obtain ⟨x,bx,kx,other⟩ := ih low (a.trans room)
    refine ⟨x,bx,kx.trans a,?_⟩
    intro m hm ok
    rcases List.mem_cons.mp hm with rfl|e
    · exact (h ok).elim
    exact other m e ok

theorem face_repeat {i L b : ℕ} (K : Size) (h : L ≤ ExplicitCurve.count b) :
    Bill i K L b ≤ H (i+1) K b :=
  ExplicitCurve.repeat_level (H i) (ExplicitCurve.srefl K) h b

theorem ordered_faces (core : Nested T) (big : primeP ≤ p) (pr : p ≤ r)
    (K : Size) (room : H (1290+1) K (observationStart r) ≤ actionDepth) :
    ∃ x, observationStart r ≤ x ∧ K x ≤ H (1290+1) K (observationStart r) ∧
      ∀ k : Menu p, ∀ ok : good k, FourAt T p x (K x) k ok := by
  let l := (Finset.univ : Finset (Menu p)).toList
  have many : l.length ≤ ExplicitCurve.count (observationStart r) := by
    have h : Fintype.card (Menu p) ≤ observationStart r :=
      (LinearChild.count_at big pr).trans (jump_order (by decide : 1 ≤ 1120) r)
    simpa only [l,Finset.length_toList,Finset.card_univ] using
      h.trans ((Nat.le_add_right _ 1).trans (ExplicitCurve.count_ge _))
  have a := face_repeat (i:=1290) K many
  obtain ⟨x,bx,kx,done⟩ := face_list core big pr K l le_rfl (a.trans room)
  exact ⟨x,bx,kx.trans a,fun k => done k (by simp [l])⟩

theorem all_faces (core : Nested T) (big : primeP ≤ p) (pr : p ≤ r)
    (j : ℕ) (room : jump (j+2500) r ≤ actionDepth) :
    ∃ x, observationStart r ≤ x ∧ x ≤ jump (j+1450) r ∧
      ∀ k : Menu p, ∀ ok : good k, FourAt T p x (jump (j+1415) x) k ok := by
  have bill : H (1290+1) (jump (j+1415)) (observationStart r) ≤ jump (j+1450) r :=
    (Support.higher (by omega : 1290+1 ≤ j+1415) _).trans
        (jump_comp (by omega) (by omega : 1120 < j+1450))
  have cap := bill.trans ((jump_order (by omega : j+1450 ≤ j+2500) _).trans room)
  obtain ⟨x,bx,kx,done⟩ := ordered_faces core big pr (jump (j+1415)) cap
  exact ⟨x,bx,((jump (j+1415)).grows _).trans (kx.trans bill),done⟩

#print axioms all_faces
end ConcreteF.Windows.Observe
