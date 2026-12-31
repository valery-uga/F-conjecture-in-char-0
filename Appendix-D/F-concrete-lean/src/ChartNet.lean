import ChartNetNorm
import ChartNetOps

/-!
# The two finite nets of the geometric construction

All the indices depend only on the reductions of the chart parameters.
In particular the second net chooses a single map for a whole earlier
list of certificate points. Neither selection uses a color or a weight.
-/
open NumberField
open scoped Classical NumberField
open RationalSections.Localization (PrimeOf placeNorm)
open RationalSections.Compactness
open ConcreteF.Final ConcreteF.Motions ConcreteF.CRT
noncomputable section
namespace ConcreteF.SecondChart

variable {k : Type*} [Field k] [NumberField k] {P : PrimeOf k}
    {s m n : ℕ} [NeZero m] {L : QuotientLift (𝓞 k) k (R P m)}
    {x y z : Pt k} {w : k}

structure BaseApprox (h : Good x y z) (L : QuotientLift (𝓞 k) k (R P m))
    (w : k) (n : ℕ) (i : DIndex (R P m)) : Prop where
  motion : small w n (dNet L i).toEquiv
  ref : refSet (dNet L i) ⊆ opSet w (n+3)
  short : Bdd w (n+9) (dPoint h (dData L i))
  close : closePt P m (dPoint h (dData L i)) (1,0)
  bound : boundedPt P (dPoint h (dData L i))

structure PlaneApprox (h : Good x y z) (L : QuotientLift (𝓞 k) k (R P m))
    (w : k) (n s : ℕ) (B : Finset (Pt k)) (i : AIndex (R P m)) : Prop where
  motion : small w (n+2) (aNet L i)
  short : ∀ r ∈ B, Bdd w (n+7) (aPoint h (aData L i) r)
  close : ∀ r ∈ B, closePt P s (aPoint h (aData L i) r) r

theorem base_net (h : Good x y z) (q : IntegralParams L x y z)
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    (l : L.SmallLifts w n)
    (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    ∃ i : DIndex (R P m), BaseApprox h L w n i := by
  obtain ⟨i,a⟩ := q.dIndex
  exact ⟨i,small_dNet l i,ref_dNet_mem l i,
    dPoint_bdd h hx hy hz (dData_bdd l i),a.close he hr h,a.bounded he hr h⟩

theorem plane_net (h : Good x y z) (q : IntegralParams L x y z)
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    (l : L.SmallLifts w n) (hy : Bdd w n y) (hz : Bdd w n z)
    (B : Finset (Pt k)) (short : ∀ r ∈ B, Bdd w n r)
    (le : s + extra P B ≤ m) :
    ∃ i : AIndex (R P m), PlaneApprox h L w n s B i := by
  obtain ⟨i,a⟩ := q.aIndex
  exact ⟨i,small_aNet l i,fun r hr' =>
      aPoint_bdd h hy hz (aData_bdd l i) (short r hr'),
    fun r hr' => a.close he hr h (room_extra hr') le⟩

/-- The comparison at the first net need only concern t. -/
theorem reference_dNet {χ : RatFunc k → Fin 4}
    (h : Good x y z) (i : DIndex (R P m))
    (tri : seen {0,1,RatFunc.X} (χ ∘ gT h))
    (same : (χ ∘ gT h) (sec (dPoint h (dData L i))) = (χ ∘ gT h) (sec (1,0))) :
    seen (refSet (dNet L i)) (χ ∘ aT h) := by
  apply reference h tri
  rw [← dPoint_eq]
  simpa only [show sec ((1,0) : Pt k) = RatFunc.X by simp [sec,RationalSections.LabelHeight.lin]] using same

/-- The relative action in the second net transports a positive list
when the corresponding finite family of comparisons succeeds. -/
theorem reference_aNet {α : Type*} {χ : RatFunc k → α}
    (h : Good x y z) (i : AIndex (R P m))
    {B : Finset (Pt k)}
    (same : ∀ r ∈ B, (χ ∘ aT h) (sec (aPoint h (aData L i) r)) =
        (χ ∘ aT h) (sec r)) :
    ∀ r ∈ B, χ (aNet L i (sec r)) = (χ ∘ aT h) (sec r) := by
  intro r hr
  have f := same r hr
  rw [aPoint_eq,Function.comp_apply] at f
  have t : ∀ R, aT h ((aT h)⁻¹ R) = R := (aT h).apply_symm_apply
  rw [t] at f
  exact f

section
variable {m₀ : ℕ} [NeZero m₀] {L₀ : QuotientLift (𝓞 k) k (R P m₀)}
    (h : Good x y z) (q : IntegralParams L₀ x y z)
    (he₀ : L₀.emb = algebraMap (𝓞 k) k) (hr₀ : L₀.red = red P m₀)
    (he : L.emb = algebraMap (𝓞 k) k) (hr : L.red = red P m)
    (l : L.SmallLifts w n)

include q he₀ hr₀ he hr l

/-- The actual net can be taken at an arbitrary positive depth even
when the original Hesse test used a different power of P. -/
theorem base_net_transfer (hx : Bdd w n x) (hy : Bdd w n y) (hz : Bdd w n z) :
    ∃ i : DIndex (R P m), BaseApprox h L w n i :=
  base_net h (q.depth (he₀.trans he.symm) hr₀ hr) he hr l hx hy hz

theorem plane_net_transfer (hy : Bdd w n y) (hz : Bdd w n z)
    (B : Finset (Pt k)) (short : ∀ r ∈ B, Bdd w n r)
    (le : s + extra P B ≤ m) :
    ∃ i : AIndex (R P m), PlaneApprox h L w n s B i :=
  plane_net h (q.depth (he₀.trans he.symm) hr₀ hr) he hr l hy hz B short le

end

#print axioms base_net
#print axioms plane_net
#print axioms reference_dNet
#print axioms reference_aNet
#print axioms base_net_transfer
#print axioms plane_net_transfer

end ConcreteF.SecondChart
