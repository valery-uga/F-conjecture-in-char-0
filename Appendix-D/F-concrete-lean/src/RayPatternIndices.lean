import RayPatternSetup
import RayMatrixAffine

/-! The finite list of reciprocal directions and its affine tests. -/
open scoped Classical
open ConcreteF.Final ConcreteF.RayLaw ConcreteF.RayMatrix
noncomputable section
namespace ConcreteF.RayPattern
variable {k : Type*} [Field k] {w c h i d : k} {D I Xi : Finset k}
  {t b l s M L : ℕ} {T : ℕ → Law k} {H R Y Z : Law k} {δ ε η : ℝ}

def indices (D : Finset k) (c : k) :=
  (D.erase c).image (fun d => (-1:k)/(d-c))

theorem index_mem (hd : d ∈ D) (ne : d ≠ c) :
    (-1:k)/(d-c) ∈ indices D c :=
  Finset.mem_image.mpr ⟨d,Finset.mem_erase.mpr ⟨ne,hd⟩,rfl⟩

theorem index_spec (hi : i ∈ indices D c) : i ≠ 0 ∧ c-1/i ∈ D := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp he
  have a := sub_ne_zero.mpr ne
  refine ⟨div_ne_zero (neg_ne_zero.mpr one_ne_zero) a,?_⟩
  rw [show c-1/((-1:k)/(e-c)) = e by field_simp; ring]
  exact mem

theorem index_depth (cheap : ∀ d ∈ D, Cheap w b d) (hc : Cheap w b c)
    (hi : i ∈ indices D c) : Cheap w (b+2) i := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact (cheap_one w b).neg.div ((cheap e (Finset.mem_erase.mp he).2).sub hc)

theorem eligible_iff {χ : RatFunc k → Fin 4} (hd : d ∈ D) (ne : d ≠ c) :
    Eligible χ h c Y Z η (indices D c) ((-1)/(d-c)) ↔
      3*η ≤ Y.avg (fun r => flag (χ (point h d (((-1)/(d-c))/r)) = 3)) ∧
      Z.avg (fun z => flag (χ (point h d z) = 3)) ≤ 1-3*η := by
  have hi := index_mem hd ne
  have nz := (index_spec hi).1
  have inverse : c-1/((-1:k)/(d-c)) = d := by field_simp [sub_ne_zero.mpr ne]; ring
  have eq : Y.avg (fun r => flag (hits χ h c ((-1)/(d-c)) r)) =
      Y.avg (fun r => flag (χ (point h d (((-1)/(d-c))/r)) = 3)) := by
    apply Y.congr
    intro r hr
    rw [hits, and_iff_right (Y.nz r hr), step_to_point h c nz, inverse]
  rw [Eligible,and_iff_right hi,and_iff_right nz,eq]
  unfold fd
  rw [inverse]

theorem prepare (pre : Prefix w t T H R δ M L) (affine : AffineAt w l Z)
    (et : (l:ℝ)⁻¹ ≤ ε) (bt : t ≤ b) (bl : b+4 ≤ l) (bs : ExplicitCurve.E (ExplicitCurve.E l) ≤ s)
    (hh : h ≠ 0) (hcheap : Cheap w s h) (csmall : Cheap w b c)
    (ismall : ∀ i ∈ I, Cheap w b i) (xsmall : ∀ r ∈ Xi, r ≠ 0 ∧ Cheap w b r) :
    Prepared w s h c Z ε (pairSet T H L) I Xi := by
  have ls : l ≤ s := (ExplicitCurve.E.grows _).trans ((ExplicitCurve.E.grows _).trans bs)
  refine ⟨hh,hcheap,csmall.rise (by omega),fun i hi => (ismall i hi).rise (by omega),
    fun r hr => ⟨(xsmall r hr).1,(xsmall r hr).2.rise (by omega)⟩,?_,?_,
    fun z => (affine.atom z).trans et,?_⟩
  · intro e he
    obtain ⟨x,y⟩ := pre.pairs e he
    exact ⟨opSet_mono w (by omega : t ≤ s) x,opSet_mono w (by omega : t ≤ s) y⟩
  · exact fun z hz => opSet_mono w bs (affine.small z hz)
  · intro i hi nz r hr r' hr' ne
    obtain ⟨rn,rs⟩ := xsmall r hr
    obtain ⟨rn',rs'⟩ := xsmall r' hr'
    refine phi_change ?_ (ismall _ hi) rs rs' nz rn rn' ne
    intro a b' an ac bc
    exact (affine.change _ _ an (ac.rise bl) (bc.rise bl)).weaken et

#print axioms index_spec
#print axioms eligible_iff
#print axioms prepare
end ConcreteF.RayPattern
