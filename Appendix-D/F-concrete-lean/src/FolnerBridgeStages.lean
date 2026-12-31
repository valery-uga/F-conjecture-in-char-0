import FolnerBridgeJoint

/-!
# Choosing the two actual finite lists and protecting the tags

A half allowance is reserved for the common outgoing boundary on the
normalized triangle. Clipping only decreases the motion losses. All
base reference events have mass one on the original table.
-/
open NumberField
open scoped Classical NumberField
open RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.SecondChart
noncomputable section
namespace ConcreteF.Physical

variable {k V : Type*} [Field k] {T : Table k} {w : k} {d : ℕ}

/-- Restriction of the tags to the initial event and the common good
set for every outgoing move. -/
def clip (T : Table k) (w : k) (d : ℕ) (C : Finset (RatFunc k))
    (E : V → T.Active → Prop) (v : V) (i : T.Active) :=
  E v i ∧ horizontal C (T.colors i) ∧ i.1.val ∈ T.safeOut w d

theorem protected_clip (T : Table k) (w : k) (d : ℕ) (C : Finset (RatFunc k))
    (E : V → T.Active → Prop) : Protected T w d (clip T w d C E) :=
  ⟨fun _ _ h => h.2.2,fun _ _ h => h.2.1.1⟩

theorem boundary_price (hd : 2^32 ≤ d) : 4/(d:ℝ) ≤ allowance := by
  have bound : (2:ℝ)^32 ≤ d := by exact_mod_cast hd
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) bound).trans
    (by norm_num [allowance])

theorem clipped_loss (test : T.tests w d) (hb : T.Boundary w d) (hd : 2^32 ≤ d)
    (C : Finset (RatFunc k)) (E : V → T.Active → Prop)
    (cov : mass T.wt (fun i => horizontal C (T.colors i) ∧ ¬∃ v, E v i) ≤ allowance/2) :
    mass T.wt (fun i => horizontal C (T.colors i) ∧ ¬∃ v, clip T w d C E v i) ≤ allowance := by
  have err : mass T.wt (fun i => horizontal C (T.colors i) ∧
         i.1.val ∉ T.safeOut w d) ≤ allowance / 2 := by
    have q := hb.anchor_out test (show 0 < d by omega)
      (fun i => horizontal C (T.colors i)) (opSet_initial w d) (fun _ h => h.1)
    rw [height_anchor] at q
    have a : (2:ℝ)^32 ≤ d := by exact_mod_cast hd
    exact (q.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) a)).trans
      (by norm_num [allowance])
  apply le_trans _ ((mass_or T.wt_nn cov err).trans_eq (by ring))
  apply mass_mono T.wt_nn
  rintro i ⟨h,no⟩
  by_cases hsafe : i.1.val ∈ T.safeOut w d
  · exact Or.inl ⟨h,fun e => by
      obtain ⟨v,ev⟩ := e
      exact no ⟨v,ev,h,hsafe⟩⟩
  · exact Or.inr ⟨h,hsafe⟩

theorem clip_movement [Fintype V] [NumberField k]
    {E : V → T.Active → Prop} {P : V → PrimeOf k} {m : V → ℕ}
    (C : Finset (RatFunc k)) (move : BaseMovement T w d E P m) :
    BaseMovement T w d (clip T w d C E) P m := by
  intro r hs hb hc
  refine le_trans (Finset.sum_le_sum fun v _ => mass_mono T.wt_nn ?_) (move r hs hb hc)
  exact fun _ h => ⟨h.1.1,h.2⟩

section
variable [NumberField k]
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    {P : ∀ j, ι j → PrimeOf k} {m : ∀ j, ι j → ℕ}
    [∀ j v, NeZero (m j v)]

set_option maxHeartbeats 700000 in
/-- Actual arithmetic slot lists in each outer stage. The second index
depends on the first, and the two selected stages apply to every draw. -/
theorem choose_stages (test : T.tests w d) (hb : T.Boundary w d)
    (hd : 2^32 ≤ d)
    (D : ∀ j, NetLifts (P j) (m j)) (n : ℕ → ℕ)
    (rdy : ∀ j < 2^30, NetReady (D j) w (n j))
    (room : ∀ j < 2^30, n j + 3 ≤ d)
    (C : ℕ → Finset (RatFunc k)) (B : ℕ → ℕ → Finset (RatFunc k))
    (co : ∀ j < 2^30, C j ⊆ C (j+1))
    (bi : ∀ j < 2^30, ∀ l < 2^30*(Fintype.card (DSlots (P j) (m j))+1),
      B j l ⊆ B j (l+1))
    (E : ∀ j, ι j → T.Active → Prop)
    (covered : ∀ j < 2^30, mass T.wt
       (fun i => horizontal (C j) (T.colors i) ∧ ¬∃ v, E j v i) ≤ allowance/2) :
    ∃ j < 2^30, ∃ l < 2^30*(Fintype.card (DSlots (P j) (m j))+1),
      ∃ stages : Stages T.wt (clip T w d (C j) (E j)) (DSlots (P j) (m j)),
        Staged T stages (C (j+1)) (B j l) (B j (l+1)) (baseList (D j)) := by
  let outer := fun j i => horizontal (C j) (T.colors i)
  let inner := fun j l i => Cert (B j l) (T.colors i)
  let slots := fun j => slotEvent (D j) T.colors
  let tags := fun j => clip T w d (C j) (E j)
  have h := Stages.make_dependent_at (V := ι)
    (J := fun j => DSlots (P j) (m j))
    T.wt_nn outer (fun j hj _ ho => horizontal_mono ho (co j hj))
    (horizontal_mass test _) slots
    (fun j hj i => (slot_mass (rdy j hj) (T.law test) (opSet_mono _ (room j hj)) i).le)
    inner (fun j hj l hl _ h => h.mono (bi j hj l hl)) tags
    (fun j hj => clipped_loss test hb hd _ _ (covered j hj))
  obtain ⟨j,hj,l,hl,st,_,later,old,new,ref⟩ := h
  refine ⟨j,hj,l,hl,st,?_,?_,?_,?_⟩
  · rw [later]; exact fun _ ht => ht
  · rw [old]; exact fun _ ht => ht
  · rw [new]; exact fun _ ht => ht
  · rw [ref]; exact fun _ _ ht => ht

end

#print axioms protected_clip
#print axioms clipped_loss
#print axioms choose_stages
end ConcreteF.Physical
