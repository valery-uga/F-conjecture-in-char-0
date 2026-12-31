import ArchCall

/-! Compare a fixed complex place with the horizontal witnesses at a possibly different width. -/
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
namespace ConcreteF.Windows.Arch
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
open Regular Observe Observe.Horizontal
variable {T : Table Ground} {p u b s r w x n d j t : ℕ} {τ δ η ρ : ℝ}
    {A B : T.Active → Prop} {m : Posn Ground} {v : AllPlaces Ground} {K : Size}

open NumberField (InfinitePlace)
open ConcreteF.TriEnergy.Residual.FixedField (sites_arch)
variable {ν : InfinitePlace Ground} {c : Ground} {q y : ℕ} {ε θ : ℝ}

def idx (x : ℕ) (ν : InfinitePlace Ground) : ↥(sites x) := ⟨_,sites_arch x ν⟩

def Call.covered (a : Call T p m x n τ δ η) (ν : InfinitePlace Ground) (i : T.Active) :=
  ∀ k, τ ≤ atCore T (a.f k (idx x ν)) i

theorem Call.constant (a : Call T p (baseShift c) x n τ δ η) (nn : 0 ≤ η) :
    placed T 1 x n x η (a.f 0) := by
  have eq : Row.motion (1:RatFunc Ground) = Signed.moveConst := by
    funext t; simp [Row.motion,Signed.moveConst]
  unfold placed
  rw [eq]
  refine Family.relax T (a.family 0) nn le_rfl ?_
  intro i g hg
  obtain ⟨z,hz,win,rfl⟩ := (placeShifts_mem _ _).mp hg
  have zero : C (0:Ground) ∈ opSet omegaK n := by rw [map_zero]; exact opSet_zero _ _
  have w0 : placeNorm i.val 0 ≤ loss x := by rw [map_zero]; unfold loss; positivity
  have box' : C z ∈ box false i.val n (loss x) :=
    mem_box.mpr ⟨0,0,z,by simp [poly],by simp,zero,zero,hz,w0,w0,win _ (Finset.mem_singleton_self _)⟩
  refine Finset.mem_image.mpr ⟨Signed.moveConst z,
    test_mem.mpr ⟨small_translation hz,translation_motion (by unfold loss; positivity) box'⟩,?_⟩
  change baseShift c * Signed.moveConst z * (baseShift c)⁻¹ = Signed.moveConst z
  exact mul_inv_eq_iff_eq_mul.mpr (comm_base z c).symm.eq

theorem Call.compare (a : Call T p (baseShift c) x n τ δ η) (core : Core T)
    {f : ↥(sites s) → T.Point → ℝ}
    (big : primeP ≤ q) (low : jump 1000 q ≤ r) (room : r ≤ actionDepth)
    (sx : s ≤ r) (wx : w ≤ r) (pw : primeP ≤ w)
    (px : primeP ≤ x) (xr : x ≤ r) (dep : E (E r) ≤ n) (old : E (E r) ≤ d)
    (nn : 0 ≤ η) (err : η ≤ initialRate q)
    (nn' : 0 ≤ ε) (err' : ε ≤ initialRate q) (ht : highLevel q ≤ τ) (lev : highLevel q ≤ θ)
    (hf : placed T 1 s d w ε f)
    (cert : ∀ i, A i → Cert (plane q) (T.colors i))
    (inc : ∀ i, A i → eligible T p (baseShift c) i)
    (hit : ∀ i, A i → θ ≤ atCore T (f (idx s ν)) i) :
    mass T.wt (fun i => A i ∧ ¬a.covered ν i) ≤ δ + loss q := by
  have one := pad_move sx pw wx old nn' err' hf
  have two := pad_move xr px xr dep nn err (a.constant nn)
  have conflict := color_conflict core big low room one two
  refine (mass_mono T.wt_nn ?_).trans (mass_or T.wt_nn a.miss conflict)
  rintro i ⟨on,no⟩
  by_cases yes : ∃ l, ∀ k, τ ≤ atCore T (a.f k l) i
  · obtain ⟨l,hl⟩ := yes
    refine Or.inr ⟨cert i on,siteMap sx (idx s ν),siteMap xr l,?_,?_,?_⟩
    · intro e
      have he : idx x ν = l := Subtype.ext (congrArg (fun j : ↥(sites r) => j.val) e)
      exact no (fun k => by rw [he]; exact hl k)
    · rw [Positive.pad_in]; exact lev.trans (hit i on)
    rw [Positive.pad_in]; exact ht.trans (hl 0)
  exact Or.inl ⟨inc i on,yes⟩

#print axioms Call.compare
end ConcreteF.Windows.Arch

