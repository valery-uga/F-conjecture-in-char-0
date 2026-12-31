import RayInitialRich
import RayOuter

/-!
# Entry of the normalized triangle into the two-ray counting table

All inclinations come from the affine ratios of a finite set V. Every
nonzero amplitude of the prescribed depth is allowed. Two distinct
elements of V suffice for both axial directions.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final
open ConcreteF.Motions (small)
open ConcreteF.RayLaw (Law)
open ConcreteF.RayStage (At Short Stable movers mem_movers)
open ConcreteF.RayPattern (Cheap)
open ConcreteF.RayCount (indices idx idx_mem idx_depth)
open ConcreteF.MoveVertex (Amplitudes)
open ConcreteF.Windows.Two (canonicalEvent inChart)
noncomputable section
namespace ConcreteF.RayInitial
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {T : Table Ground} {s n b : ℕ} {V : Finset Ground} {H R Q : Law Ground}
    {g : Posn Ground} {p : Paint} {q ω : ℝ} {a a' c c' : Ground}

theorem endpoints (many : 2 ≤ V.card) : 0 ∈ indices V ∧ 1 ∈ indices V := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp many
  have e := idx_mem (V:=V) ⟨u,hu⟩ ⟨v,hv⟩ ⟨u,hu⟩
  have f := idx_mem (V:=V) ⟨u,hu⟩ ⟨v,hv⟩ ⟨v,hv⟩
  exact ⟨by simpa [idx] using e,by simpa [idx,div_self (sub_ne_zero.mpr ne.symm)] using f⟩

theorem admitted_movers (many : 2 ≤ V.card) (hs : Short H s)
    (ha : At s a) (hc : At s c) (nz : Amplitudes a a' c c') :
    admitted (indices V) (movers (s+6)) H a c := by
  refine ⟨(endpoints many).1,(endpoints many).2,?_⟩
  intro h hh
  have nh := H.nz _ hh
  exact ⟨mem_movers.mpr ⟨mul_ne_zero nh nz.na,(Cheap.mul (hs _ hh) ha).rise (by omega)⟩,
    mem_movers.mpr ⟨mul_ne_zero nh nz.nc,(Cheap.mul (hs _ hh) hc).rise (by omega)⟩⟩

theorem included_movers (dirs : ∀ v ∈ V, At s v) (hs : Short H s) (tested : s+7 ≤ n) :
    Included (indices V) (movers (s+6)) H n := by
  apply included_of_depth (t:=s+6) _ _ _ _ tested
  · exact fun i hi => opSet_mono _ (by omega) (idx_depth dirs i hi)
  · exact fun _ ha => (mem_movers.mp ha).1
  · exact fun _ ha => (mem_movers.mp ha).2
  · exact hs.mono (by omega)

theorem entry (many : 2 ≤ V.card) (dirs : ∀ v ∈ V, At s v)
    (hs : Short H s) (ha : At s a) (hc : At s c) (nz : Amplitudes a a' c c')
    (hg : small omegaK s g) (tested : s+7 ≤ n) (room : s+2*s+12 ≤ b)
    (start : q ≤ mass T.wt (fun j => canonicalEvent n a a' c c' (inChart T g p j))) :
    admitted (indices V) (movers (s+6)) H a c ∧
    q ≤ mass (weight T b H) (Loaded T b H p (indices V) (movers (s+6)) a a' c c') :=
  ⟨admitted_movers many hs ha hc nz,
    product_lower T H p (included_movers dirs hs tested) hg hs room start⟩

theorem Anchors.of_moves (all : ∀ t : Ground, At s t → t ≠ 0 → Moves H R Q ω t)
    (h : Amplitudes a a' c c') (ha : At s a) (ha' : At s a') (hc : At s c) (hc' : At s c') :
    Anchors H R Q ω a a' c c' :=
  ⟨h.na,h.nb,h.nc,h.nd,all _ ha h.na,all _ ha' h.nb,all _ hc h.nc,all _ hc' h.nd⟩

#print axioms endpoints
#print axioms entry
#print axioms Anchors.of_moves
end ConcreteF.RayInitial
