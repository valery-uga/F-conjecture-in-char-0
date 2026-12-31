import StarMotion

/-! The two starred coordinates share one factorization and scaling rule. -/
open scoped Classical
open ConcreteF.Final ConcreteF.Motions ConcreteF.TriEnergy ConcreteF.SecondChart
open RationalSections.Localization (AllPlaces placeNorm)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD
variable {a r : Groundˣ} {p q : Ground} {v : AllPlaces Ground} {d n : ℕ} {ε : ℝ}

theorem norm_depth (w : Bool) (ma : C a.val ∈ opSet omegaK d)
    (mr : C r.val ∈ opSet omegaK d) (mp : C p ∈ opSet omegaK (d+16))
    (mq : C q ∈ opSet omegaK (d+16)) :
    small omegaK (d+20) (normalized w a r p q) := by
  have up : d ≤ d+20 := Nat.le_add_right _ _
  have s : (scalarUnit (r*a)).val ∈ opSet omegaK (d+20) := by
    rw [scalarUnit,Units.val_mk0,Units.val_mul,map_mul]
    exact opSet_mono _ (by omega) (opSet_mul mr ma)
  cases w
  · exact small_motion (opSet_mono _ up ma) (by rw [map_zero]; exact opSet_zero _ _) s
      (opSet_mono _ (by omega) (lin_mem mp mq))
  refine small_motion (opSet_mono _ up ma) ?_ s ?_
  · rw [map_sub,map_one]
    exact opSet_mono _ (by omega) (opSet_sub (opSet_one _ _) ma)
  refine lin_mem (opSet_mono _ (by omega) mp) ?_
  simp only [map_sub,map_mul,map_one]
  have v := opSet_sub (opSet_one _ _) (opSet_mul mr ma)
  exact opSet_sub (opSet_sub (opSet_mono _ (by omega) v) mp) (opSet_mono _ (by omega) mq)

def starTests (w : Bool) (v : AllPlaces Ground) (n : ℕ) (ε : ℝ) :=
  (tests false true v n ε).image (fun g => starChart w*g*(starChart w)⁻¹)

def turns (w : Bool) (v : AllPlaces Ground) (n : ℕ) (ε : ℝ) :=
  (tests false false v n ε).filter (Scaled (Row.motion (poleDir w)) v n)

theorem star_factors (w : Bool) (small : ε ≤ 1) (dn : d+20 ≤ n)
    {g : Posn Ground} (hg : g ∈ starTests w v d ε) :
    ∃ l ∈ axisSet (Row.motion (poleDir w)) v n ε, ∃ h ∈ turns w v n (5*ε), g = l*h := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨sm,test⟩ := test_mem.mp hy
  obtain ⟨a,t,r,p,q,c,rfl,_,star,na,_,nr,np,nq,nc⟩ := test.data
  obtain rfl := star rfl
  obtain ⟨ma,_,mr,dep⟩ := params sm
  change C r.val ∈ opSet omegaK d at mr
  obtain ⟨mp,mq,mc⟩ := extract dep
  refine ⟨_,Finset.mem_image.mpr ⟨c,Signed.mem_addWin.mpr
    ⟨opSet_mono _ (by omega) mc,fun j h => by rw [Finset.mem_singleton.mp h]; exact nc⟩,rfl⟩,
    normalized w a r p q,?_,normalized_eq _ _ _ _ _ _⟩
  exact Finset.mem_filter.mpr ⟨test_mem.mpr ⟨(norm_depth w ma mr mp mq).mono dn,
    norm_window w nr na np nq small⟩,norm_scales w (opSet_mono _ (by omega) mr) nr small⟩

#print axioms star_factors
end ConcreteF.Windows.Observe
