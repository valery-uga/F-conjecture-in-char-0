import ResidualDesign

/-! # From local designs to the simultaneous finite allocation -/
open MeasureTheory Set
open scoped Classical BigOperators
open ConcreteF.Final ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.TriEnergy.Residual.Reservation
open Cyclic Scale
variable {A P I B k : Type} {K : P → Type} [∀ v, NormedField (K v)]
    [Field k] [Fintype A] [Fintype P] [Fintype B]

variable {χ : k →+* Space A K} {S : I → Finset kˣ} {pairs : Finset (k × k)}
    {t : ℝ} {J H : Type} [CommMonoid H] [Fintype J]
    [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
    (D : Design χ S pairs B t)

variable [∀ v, IsUltrametricDist (K v)] [Fintype I] [Nonempty I]
    {z : k} {e n : ℕ} {R : Scale H (Space A K) k} {G : J → H}
    {P₀ : ScalarLaw z e t → Prop}

omit [Fintype I] [Nonempty I] in
theorem Design.mask_close (i : I) (a : ↥(S i)) :
    TV t (D.old.law.map (fun x => gen A (D.pool.sites i) (D.pool.genVal i) a * x))
      (D.old.law.map (fun x => χ a.val.val * x)) := by
  have close := D.old.restricted (T := D.pool.sites i) (χ a.val.val) D.pos D.small
    D.cost (D.arch i a) (D.unit i a) (D.fin i a)
  unfold gen
  rw [D.principal i a]
  exact close

omit [Fintype I] [Nonempty I] in
theorem Pool.mask_stable {L : I → Type} [∀ i, Fintype (L i)] (F : Pool A K L B)
    (wide : 1 ≤ ((F.N:ℝ)+2)*t) (i : I) (a : L i) (p : Space A K)
    (hp : Integral (F.sites i) p) :
    TV (2*t) (shiftBy (F.part i) p)
      ((shiftBy (F.part i) p).map (fun x => gen A (F.sites i) (F.genVal i) a * x)) := by
  unfold Pool.part
  exact reservedLaw_shift (μ := F.rootLaw) (g := F.genVal i) (N := F.N) (T := F.sites i)
    (F.inv i) (F.nz i) wide hp a

omit [Fintype I] [Nonempty I] in
theorem Design.good (C : GridChecks D z e R G n) (b : k × k) (hb : b ∈ pairs)
    (x : Space A K) (hx : x ∈ D.pool.domain) (y : Space A K) (hy : y ∈ D.pool.domain) :
    ∃ exc : Finset I, exc.card ≤ 2 ∧
    ∀ i, i ∉ exc → ∀ a : ↥(S i), ∃ (s : J) (p : Space A K → Space A K), Measurable p ∧
      TV t (D.old.law.map (R.mul (G s))) (D.old.law.map p) ∧
      (∀ g : Grid J n, Principal t D.old.law (R.round (point G g)) a.val.val p) ∧
      TV (2*t) (shiftBy (D.pool.part i) (linear χ b x y))
        ((shiftBy (D.pool.part i) (linear χ b x y)).map (R.mul (G s))) := by
  obtain ⟨exc,small,work⟩ := Occupied.exceptions (a := χ b.1) (b := χ b.2)
    (D.pool.occupied hx) (D.pool.occupied hy)
    (fun i => (D.coeffSites b hb i).1) (fun i => (D.coeffSites b hb i).2)
  refine ⟨exc,small,?_⟩
  intro i hi a
  obtain ⟨l,eq⟩ := C.mask i a
  refine ⟨l,fun z => χ a.val.val*z,measurable_const.mul measurable_id,?_,C.principal i a,?_⟩
  · rw [funext eq]
    exact D.mask_close i a
  rw [funext eq]
  exact D.pool.mask_stable D.wide i a (linear χ b x y) (work i hi)

set_option maxHeartbeats 1100000 in
def Design.allocate (C : GridChecks D z e R G n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (valid : ∀ (g : Grid J n) (q : ScalarLaw z e t),
      Atomic D.pool.sample (R.round (point G g)) (scalar q) → P₀ q) :
    Allocation R G n D.old.law (D.mesh.padded D.active) S pairs P₀ where
  part := D.pool.part
  prob := fun _ => inferInstance
  domain := D.pool.domain
  full := D.pool.full
  j := C.j
  Λ := C.Λ
  coords := C.cells
  integral := C.integral
  center := linear χ
  first := D.old.refine D.mesh C.net D.active D.fitOld D.oldOff D.rate C.mesh
  short := C.short
  atom g := D.pool.atoms ht ht' C.site (fun y => (C.j (point G g) y).1 C.site)
    (fun b x => (C.ac g x C.site).trans (C.atom b))
  allowed := valid
  finite i p h := D.pool.part_finite i p (C.compact h)
  move b hb x _ y _ i g :=
    D.pool.displacement_cost χ _ (C.comm _) b _ i x y D.pos D.small
      (D.cost.trans (by linarith only [ht])) (d := fun _ => C.error) (e := fun _ => C.error)
      (C.ac g) (C.fc g) (C.arch b hb) (C.fin b hb)
  split := by
    intro b hb x hx y hy i
    have px := D.pool.integral_off D.reserve D.outside hx
    have py := D.pool.integral_off D.reserve D.outside hy
    have hp := linear_integral χ b (D.coeff b hb).1 (D.coeff b hb).2 px py
    exact D.pool.refine D.mesh C.net D.active D.reserve D.outside D.rate C.mesh i _ hp
      (D.fit b hb x hx y hy i)
  good := D.good C

#print axioms Design.allocate
end ConcreteF.TriEnergy.Residual.Reservation
