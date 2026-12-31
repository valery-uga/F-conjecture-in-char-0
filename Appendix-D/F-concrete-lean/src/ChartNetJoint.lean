import ChartNet
import ChartJoint

/-!
# Simultaneous finite nets at arbitrarily many places

DSlots is the disjoint union of the base nets. Its elements are all
the indices counted in the inner telescoping estimate. The representatives
and reference tests can be formed before any of the Hesse matrices are
chosen. Global matrices can use a different depth at every place.
-/
open scoped Classical NumberField
open NumberField
open RationalSections.LabelHeight RationalSections.Compactness
open RationalSections.Localization (PrimeOf)
open ConcreteF.Final ConcreteF.CRT
noncomputable section
namespace ConcreteF

namespace SecondChart

variable {k V : Type*} [Field k] [NumberField k]

abbrev DSlots (P : V → PrimeOf k) (m : V → ℕ) :=
  Σ v : V, DIndex (R (P v) (m v))

abbrev ASlots (P : V → PrimeOf k) (m : V → ℕ) :=
  Σ v : V, AIndex (R (P v) (m v))

abbrev NetLifts (P : V → PrimeOf k) (m : V → ℕ) :=
  ∀ v, QuotientLift (𝓞 k) k (R (P v) (m v))

theorem dSlots_count [Fintype V] (P : V → PrimeOf k) (m : V → ℕ) :
    Fintype.card (DSlots P m) ≤ ∑ v, Fintype.card (R (P v) (m v)) ^ 2 := by
  unfold DSlots
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun _ _ => dCount

theorem aSlots_count [Fintype V] (P : V → PrimeOf k) (m : V → ℕ) :
    Fintype.card (ASlots P m) ≤ ∑ v, Fintype.card (R (P v) (m v)) ^ 4 := by
  unfold ASlots
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun _ _ => aCount

variable {P : V → PrimeOf k} {m : V → ℕ} [∀ v, NeZero (m v)]
    {w : k} {n : ℕ}

def slotLabels (Ls : NetLifts P m) (i : DSlots P m) : Finset (RatFunc k) :=
  refSet (dNet (Ls i.1) i.2)

def slotEvent {I : Type*} (Ls : NetLifts P m) (χ : I → RatFunc k → Fin 4)
    (i : DSlots P m) (r : I) : Prop :=
  seen (slotLabels Ls i) (χ r)

structure NetReady (Ls : NetLifts P m) (w : k) (n : ℕ) : Prop where
  emb : ∀ v, (Ls v).emb = algebraMap (𝓞 k) k
  red : ∀ v, (Ls v).red = CRT.red (P v) (m v)
  size : ∀ v, (Ls v).SmallLifts w n

variable {Ls : NetLifts P m}

omit [∀ v, NeZero (m v)] in
theorem NetReady.mono (a : NetReady Ls w n) {n' : ℕ} (le : n ≤ n') :
    NetReady Ls w n' :=
  ⟨a.emb,a.red,fun v y => opSet_mono w le (a.size v y)⟩

theorem slot_mem (rdy : NetReady Ls w n) (i : DSlots P m) :
    slotLabels Ls i ⊆ opSet w (n+3) :=
  ref_dNet_mem (rdy.size i.1) i.2

theorem slot_mass {I : Type*} [Fintype I] {wt : I → ℝ}
    {χ : I → RatFunc k → Fin 4} {S : Finset (RatFunc k)}
    (rdy : NetReady Ls w n) (law : ArrayLaw S wt χ)
    (inc : opSet w (n+3) ⊆ S) (i : DSlots P m) :
    mass wt (slotEvent Ls χ i) = 1 :=
  ref_dNet_mass (rdy.size i.1) i.2 law inc

omit [∀ v, NeZero (m v)] in
theorem net_ready [Fintype V] {t : ℕ} [NeZero t] [IsCyclotomicExtension {t} ℚ k]
    (hw : IsPrimitiveRoot w t) (P : V → PrimeOf k) (m : V → ℕ)
    (le : liftDepth t (modulus P m) ≤ n) :
    NetReady (P := P) (m := m) (localLift hw P m) w n :=
  ⟨fun _ => rfl,fun _ => rfl,fun v y => opSet_mono w le (localLift_small hw P m v y)⟩


def aSlotMotion (Ls : NetLifts P m) (i : ASlots P m) : Posn k :=
  aNet (Ls i.1) i.2

/-- The list S'' in the two-net argument. -/
def aUnion [Fintype V] (Ls : NetLifts P m) (B : Finset (Pt k)) : Finset (RatFunc k) :=
  Finset.univ.biUnion fun i : ASlots P m => (B.image sec).image (aSlotMotion Ls i)

theorem aSlot_small (rdy : NetReady Ls w n) (i : ASlots P m) :
    Motions.small w (n+2) (aSlotMotion Ls i) :=
  small_aNet (rdy.size i.1) i.2

theorem aUnion_contains [Fintype V] (Ls : NetLifts P m) (B : Finset (Pt k))
    (i : ASlots P m) : (B.image sec).image (aSlotMotion Ls i) ⊆ aUnion Ls B :=
  fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩

theorem aSlot_mem (rdy : NetReady Ls w n) (i : ASlots P m)
    {r : Pt k} (hr : Bdd w n r) :
    aSlotMotion Ls i (sec r) ∈ opSet w (n+5) := by
  rw [aSlotMotion,aNet_sec]
  have h := aData_bdd (rdy.size i.1) i.2
  exact opSet_add (opSet_mono _ (by omega) h.1.sec_mem)
    (opSet_mul (opSet_mono _ (by omega) h.2.1) (opSet_add
      (opSet_mul (opSet_mono _ (Nat.le_succ _) hr.1)
        (opSet_sub (opSet_X _ _) h.2.2)) (opSet_mono _ (by omega) hr.2)))

theorem aUnion_mem [Fintype V] (rdy : NetReady Ls w n)
    {B : Finset (Pt k)} (short : ∀ r ∈ B, Bdd w n r) :
    aUnion Ls B ⊆ opSet w (n+5) := by
  intro u hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
  exact aSlot_mem rdy i (short r hr)

/-- The point of the coefficient plane corresponding to a moved label. -/
def movedPt (Ls : NetLifts P m) (i : ASlots P m) (r : Pt k) : Pt k :=
  let p := aData (Ls i.1) i.2
  (p.1.1 + p.2.1*r.1, p.1.2+p.2.1*(r.2-r.1*p.2.2))

theorem movedPt_eq (Ls : NetLifts P m) (i : ASlots P m) (r : Pt k) :
    sec (movedPt Ls i r) = aSlotMotion Ls i (sec r) := by
  rw [aSlotMotion,aNet_sec]
  simp only [movedPt,sec,lin,map_add,map_mul,map_sub]
  ring

omit [∀ v, NeZero (m v)] in
theorem movedPt_bdd (rdy : NetReady Ls w n) (i : ASlots P m)
    {r : Pt k} (hr : Bdd w n r) : Bdd w (n+4) (movedPt Ls i r) := by
  let p := aData (Ls i.1) i.2
  have h : ABdd w n p := aData_bdd (rdy.size i.1) i.2
  constructor
  · change RatFunc.C (p.1.1 + p.2.1*r.1) ∈ _
    rw [map_add,map_mul]
    exact opSet_mono _ (show n+2 ≤ n+4 by omega)
      (opSet_add (opSet_mono _ (Nat.le_succ _) h.1.1) (opSet_mul h.2.1 hr.1))
  change RatFunc.C (p.1.2+p.2.1*(r.2-r.1*p.2.2)) ∈ _
  rw [map_add,map_mul,map_sub,map_mul]
  exact opSet_add (opSet_mono _ (by omega) h.1.2) (opSet_mul
    (opSet_mono _ (by omega) h.2.1)
    (opSet_sub (opSet_mono _ (Nat.le_succ _) hr.2) (opSet_mul hr.1 h.2.2)))

def movedList [Fintype V] (Ls : NetLifts P m) (B : Finset (Pt k)) : Finset (Pt k) :=
  Finset.univ.biUnion fun i : ASlots P m => B.image (movedPt Ls i)

omit [∀ v, NeZero (m v)] in
theorem movedList_bdd [Fintype V] (rdy : NetReady Ls w n)
    {B : Finset (Pt k)} (short : ∀ r ∈ B, Bdd w n r) :
    ∀ r ∈ movedList Ls B, Bdd w (n+4) r := by
  intro u hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  exact movedPt_bdd rdy i (short r hr)

theorem movedList_labels [Fintype V] (Ls : NetLifts P m) (B : Finset (Pt k)) :
    (movedList Ls B).image sec = aUnion Ls B := by
  ext u
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    rw [movedPt_eq]
    exact aUnion_contains Ls B i (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hr))
  intro hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨movedPt Ls i r,
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hr⟩,
    movedPt_eq Ls i r⟩

end SecondChart

open SecondChart
namespace Final.Joint

variable {k I V : Type*} [Field k] [NumberField k] [Fintype I] [Fintype V]
    {P : V → PrimeOf k} {m₀ m : V → ℕ} [∀ v, NeZero (m₀ v)] [∀ v, NeZero (m v)]
    {w : k} {n d : ℕ} {S : Finset (RatFunc k)} {z : 𝓞 k}
    {G : QuotientLift (𝓞 k) k (∀ v, R (P v) (m₀ v))}
    {L : NetLifts P m₀} {Ls : NetLifts P m}
    {wt : I → ℝ} {W : V → I → ℝ} {χ : I → RatFunc k → Fin 4} {e : V → ℝ}

variable (j : Joint G L w d S wt χ W e)
    (emb : G.emb = algebraMap (𝓞 k) k) (rd : G.red = reduction P m₀)
    (hz : (G.emb z)^3 = 1) (ne : G.emb z ≠ 1)

include j emb rd hz ne

theorem net_params (rdy : NetReady Ls w n)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) (v : V) :
    let X := globalPt G z (fun u => (a u).val)
    IntegralParams (Ls v) (X t.val.1) (X t.val.2.1) (X t.val.2.2) := by
  have q := integral_global j.same j.red (Nine.quadratic hz ne)
    (m := fun u => (a u).val) (a v).property t
  have e₀ : (L v).red = CRT.red (P v) (m₀ v) := by
    ext b
    rw [j.red,rd,reduction_apply]
  exact q.depth (((j.same v).trans emb).trans (rdy.emb v).symm) e₀ (rdy.red v)

variable [Nonempty V]

theorem base_net (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (rdy : NetReady Ls w n) (depth : d+5 ≤ n)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) :
    ∃ i : ∀ v, DIndex (R (P v) (m v)), ∀ v,
      BaseApprox (j.chart_good hz ne a t) (Ls v) w n (i v) := by
  have b (r) := (j.bdd_global ez (fun u => (a u).val) r).mono depth
  exact Classical.skolem.mp fun v =>
    SecondChart.base_net (j.chart_good hz ne a t) (j.net_params emb rd hz ne rdy a t v)
      (rdy.emb v) (rdy.red v) (rdy.size v) (b _) (b _) (b _)

theorem plane_net (ez : RatFunc.C (G.emb z) ∈ opSet w d)
    (rdy : NetReady Ls w n) (depth : d+5 ≤ n)
    (B : Finset (Pt k)) (short : ∀ r ∈ B, Bdd w n r)
    (s : V → ℕ) (le : ∀ v, s v + extra (P v) B ≤ m v)
    (a : JointDraw (fun v => (L v).red z)) (t : TripleIndex) :
    ∃ i : ∀ v, AIndex (R (P v) (m v)), ∀ v,
      PlaneApprox (j.chart_good hz ne a t) (Ls v) w n (s v) B (i v) := by
  have b (r) := (j.bdd_global ez (fun u => (a u).val) r).mono depth
  exact Classical.skolem.mp fun v =>
    SecondChart.plane_net (j.chart_good hz ne a t) (j.net_params emb rd hz ne rdy a t v)
      (rdy.emb v) (rdy.red v) (rdy.size v) (b _) (b _) B short (le v)

end Final.Joint

#print axioms SecondChart.aUnion_mem
#print axioms SecondChart.movedList_labels
#print axioms SecondChart.net_ready
#print axioms SecondChart.slot_mass
#print axioms Final.Joint.net_params
#print axioms Final.Joint.base_net
#print axioms Final.Joint.plane_net

end ConcreteF
