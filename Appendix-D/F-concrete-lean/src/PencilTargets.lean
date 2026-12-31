import PencilNine

/-!
# A regular pencil at controlled arithmetic depth

The threshold here is set by the requested loss and does not depend
on the later drift, the continuation, or the selected window.
-/
open scoped Classical
open ExplicitCurve
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.CRT
open ConcreteF.TriEnergy.Residual.FixedField
open ConcreteF.SecondChart (Pick Bdd)
open ConcreteF.JointWindow (Near UnitVector Valid)
noncomputable section
namespace ConcreteF.Pencil
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def portion (α : ℝ) := α/54
def charge (α : ℝ) := α/(4*(M:ℝ))
def firstLevel (α : ℝ) := ((portion α)^3/2^16)/4
def outcome (α : ℝ) := height (charge α) (firstLevel α) / (M:ℝ)
def drift (α η : ℝ) := initialRate (charge α) (firstLevel α) η
def pencilWidth (u x : ℕ) (α η : ℝ) :=
  finalWidth (u+4) (charge α) (firstLevel α) η (width x)
def pencilCost (α η : ℝ) (D : ℕ) :=
  fullCost (charge α) (firstLevel α) η D

theorem cost_mono (α η : ℝ) {d n : ℕ} (h : d ≤ n) : pencilCost α η d ≤ pencilCost α η n :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h 2) _) _

theorem cost_ge (α η : ℝ) (d : ℕ) : d ≤ pencilCost α η d :=
  (Nat.le_add_right _ 2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

def adjusted (α η : ℝ) (K : Size) : Size where
  eval x := pencilCost α η (K x)
  mono h := cost_mono _ _ (K.mono h)
  grows _ := (K.grows _).trans (cost_ge _ _ _)

variable {T : Table Ground} {r : Nine} {x u d D : ℕ} {α η : ℝ}

theorem portion_pos (ha : 0 < α) : 0 < portion α := by unfold portion; positivity
theorem portion_le (ha : α ≤ 1) : portion α ≤ 1 := by unfold portion; linarith
theorem exact_charge (α : ℝ) : 27*portion α + M*(2*charge α) = α := by
  unfold portion charge M; norm_num; ring

theorem appropriate (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < η) (he1 : η ≤ 1) :
    Valid (charge α) (firstLevel α) η := by
  have b : (1:ℝ) ≤ M := by unfold M; norm_num
  have m := M_pos
  have a := portion_pos ha
  refine ⟨by unfold charge; positivity,?_,by unfold firstLevel; positivity,?_,he,he1⟩
  · rw [charge,div_le_iff₀ (by positivity)]; linarith
  have c := pow_le_one₀ a.le (portion_le ha1) (n := 3)
  unfold firstLevel
  linarith only [c]

theorem outcome_pos (ha : 0 < α) (ha1 : α ≤ 1) : 0 < outcome α :=
  div_pos (valid2 (appropriate ha ha1 zero_lt_one le_rfl)).level_pos M_pos

theorem width_positive (u : ℕ) (α η : ℝ) (hx : primeP ≤ x) :
    0 < pencilWidth u x α η :=
  width_pos _ _ _ _ (TriEnergy.Residual.FixedField.width_pos hx)

structure Range (u A : ℕ) (α η : ℝ) : Prop where
  big : primeP ≤ A
  degree : primeP ≤ u+4
  coeff : scalarBound (u+4) ≤ A
  flat : scalarBound primeP ≤ A
  input : u+9 ≤ A
  ha : 0 < α
  ha1 : α ≤ 1
  he : 0 < η
  he1 : η ≤ 1
  tol : (driftRate (portion α) (drift α η))⁻¹ ≤ A

variable {A : ℕ}

theorem Range.valid (h : Range u A α η) : Valid (charge α) (firstLevel α) η :=
  appropriate h.ha h.ha1 h.he h.he1

theorem one_certificate (h : Range u A α η)
    (hr : ∀ i, Bdd omegaK u (r i)) (ac : A ≤ x)
    (dd : u+4+5 ≤ D) (dn : u+2 ≤ d) (test : T.tests omegaK d)
    (ready : ∀ i, Ready T (X r i) (Y r i) (Z r i) x (pencilCost α η D)
      (portion α) (drift α η)) :
    ∃ w : T.Point → ℝ, UnitVector T w ∧ Joint T w (sites x) (pencilWidth u x α η) (u+4) D η ∧
      mass T.wt (fun i => present T r i ∧ w (row T T.core i) < outcome α) ≤ α := by
  obtain ⟨f,unit,near,bad⟩ := occurrences hr dn test (initial_pos h.valid) ready
  have large := h.big.trans ac
  have live : (sites x).Nonempty :=
    Finset.nonempty_coe_sort.mp (sites_nonempty x)
  have wpos := TriEnergy.Residual.FixedField.width_pos large
  have wunit := (width_small large).le.trans (by norm_num : (1:ℝ)/10 ≤ 1)
  obtain ⟨w,uw,jw,miss⟩ := merge h.valid live wpos wunit h.degree dd
    (edge_bound hr) unit near
  refine ⟨w,uw,jw,le_trans (mass_mono T.wt_nn ?_)
    ((mass_or T.wt_nn bad miss).trans_eq (exact_charge α))⟩
  rintro i ⟨pi,low⟩
  by_cases a : ∃ j, holds T (edge r) f (firstLevel α) j i
  · exact .inr ⟨a,low⟩
  exact .inl ⟨pi,a⟩

theorem family {I : Type} [Fintype I] (K : Size) (h : Range u A α η) (R : I → Nine)
    (hr : ∀ j i, Bdd omegaK u (R j i)) (few : Fintype.card I*27 ≤ count A)
    (test : T.tests omegaK d) (ex : (T.expand omegaK d).card ≤ 2*T.core.card)
    (lim : H 4 (adjusted α η K) A + 3*u + 30 ≤ d) :
    ∃ c, A ≤ c ∧ pencilCost α η (K c) ≤ H 4 (adjusted α η K) A ∧
      ∀ j, ∃ w : T.Point → ℝ, UnitVector T w ∧
        Joint T w (sites c) (pencilWidth u c α η) (u+4) (K c) η ∧
          mass T.wt (fun i => present T (R j) i ∧ w (row T T.core i) < outcome α) ≤ α := by
  have le := h.input
  have many : Fintype.card (I × Pick) ≤ count A := by
    rw [Fintype.card_prod,SecondChart.pick_count]
    exact few
  obtain ⟨c,ac,price,w⟩ := common (fun i : I × Pick => X (R i.1) i.2)
    (fun i => Y (R i.1) i.2) (fun i => Z (R i.1) i.2)
    (adjusted α η K) h.big h.degree h.coeff h.flat (by omega)
    (fun i => hr _ _) (fun i => hr _ _) (fun i => hr _ _)
    many (portion_pos h.ha) (portion_le h.ha1) (initial_pos h.valid)
    h.tol test ex lim
  have dep : u+4+5 ≤ K c := le.trans (ac.trans (K.grows _))
  refine ⟨c,ac,price,fun j => ?_⟩
  exact one_certificate h (hr j) ac dep (by omega) test (fun i => w (j,i))

#print axioms one_certificate
#print axioms family
end ConcreteF.Pencil
