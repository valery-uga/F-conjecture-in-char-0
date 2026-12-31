import SignedCutFromPair
import SignedCutReplace
import SpectralCut

/-! # Signed cut motion from the group algebra operators of Note F -/

open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Signed
open Spectral
universe u
variable {k G J A : Type*} {S : Type u} [Field k] [CommGroup G] [Fintype J]
    [Fintype A] [Fintype S] (T : Table k) (D : G →* Posn k)
    {q : S → A → ℝ} (hq : ∀ v, IsLaw (q v))
    (x : S → A → G) (v₀ : S) {b : T.Point → ℝ} {t : ℝ}

/-- All the arithmetic questions for a selected family, before replacing
the auxiliary multipliers y by the requested multipliers a. -/
def LiftTests (q : S → A → ℝ) (x : S → A → G) (b : T.Point → ℝ)
    (C : J → Cut S) (a : J → G) (t : ℝ) : Prop :=
  ∃ z : J → S → G,
    (∀ H : Cut J,
      rootNorm T (shift T (D (maskProd (fun j => auxiliary (a j) (C j) (z j)) H)) b - b)
        ≤ 3*t) ∧
    (∀ j v, C j v = false →
      rootNorm T (shift T (D (z j v)) (applyOp T D (R (q v) (x v)) b) -
        applyOp T D (R (q v) (x v)) b) ≤ portError S t)

def pieces (q : S → A → ℝ) (x : S → A → G) (v₀ : S) (b : T.Point → ℝ) (i : S) :=
  applyOp T D (B q x v₀ i) b

include hq in
theorem cut_motion (hb : FiniteVec T b) (ht : 0 ≤ t)
    (C : J → Cut S) (a : J → G)
    (dis : ∀ i j v, C i v = true → C j v = true → i = j)
    (sz : Fintype.card J ≤ Fintype.card S)
    (tests : LiftTests T D q x b C a t) :
    ∑ j, sqNorm T (shift T (D (a j)) (part T (pieces T D q x v₀ b) (C j)) -
      part T (pieces T D q x v₀ b) (C j)) ≤ (8*t)^2 := by
  let : Nonempty S := ⟨v₀⟩
  obtain ⟨z,ctrl,localH⟩ := tests
  have drift := toggle_replace T D (fun j => Bcut q x v₀ (C j)) hb ht sz C a z ctrl
    (Bcut_disjoint T D hq x v₀ C dis) (fun j v hv =>
      (Bcut_motion T D hq x v₀ (C j) v hv (z j v) hb).trans (localH j v hv))
  simp only [apply_Bcut] at drift
  exact drift

include hq in
theorem pair_motion (hb : FiniteVec T b) (ht : 0 ≤ t)
    (Y : Cut S → Finset G)
    (single : ∀ a : S → G, (∀ j, a j ∈ insert 1 (Y (alone j))) →
      LiftTests T D q x b alone a t)
    (each : ∀ C, ∀ a ∈ Y C,
      LiftTests T D q x b (fun _ : Unit => C) (fun _ => a) t) :
    PairMotion T (pieces T D q x v₀ b) t (fun C => (Y C).image D) := by
  constructor
  · intro C l hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    have r := cut_motion T D hq x v₀ hb ht (fun _ : Unit => C) (fun _ => a)
      (fun i j _ _ _ => Subsingleton.elim i j)
      (by have : Nonempty S := ⟨v₀⟩; rw [Fintype.card_unit]; exact Fintype.card_pos) (each C a ha)
    rw [Fintype.sum_unique] at r
    exact Real.sqrt_le_iff.mpr ⟨by positivity,r⟩
  intro L hL
  have sel (j : S) : ∃ a ∈ insert 1 (Y (alone j)), D a = L j := by
    rcases Finset.mem_insert.mp (hL j) with h|h
    · exact ⟨1,Finset.mem_insert_self _ _, (map_one D).trans h.symm⟩
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact ⟨a, Finset.mem_insert_of_mem ha, e⟩
  choose a mem eq using sel
  have r := cut_motion T D hq x v₀ hb ht alone a
    (fun i j v hi hj => (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj))
    le_rfl (single a mem)
  simp only [part_alone,eq] at r
  exact r

#print axioms cut_motion
#print axioms pair_motion
end ConcreteF.TriEnergy.Signed
