import StarsCost

/-!
# A finite row exclusion with all coordinate and accuracy bounds

The support of the initial witness is arbitrary inside a specified
expansion. Its size does not enter the requested tolerance. The finite
test of each translation along h has depth cap x in its scalar argument.
The expansion depth a is added to the table requirement afterwards.
-/

open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.Motions
open RationalSections.LabelHeight RationalSections.Compactness
open ExplicitCurve (P E)
noncomputable section
namespace ConcreteF.Row
variable {k J : Type*} [Field k] {w : k} {x a d : ℕ}

theorem expand_mono (T : Table k) (w : k) (hle : a ≤ d) :
    T.expand w a ⊆ T.expand w d := by
  intro u hu
  obtain ⟨g,hg,f,hf,rfl⟩ := Finset.mem_image₂.mp hu
  exact Finset.mem_image₂.mpr ⟨g,mem_pool.mpr ((mem_pool.mp hg).mono hle),f,hf,rfl⟩

variable [CharZero k] [Fintype J] {α : ℝ}
variable {T : Table k} {U : Finset (Posn k)} {o v h r₀ : RatFunc k}

/-- The data of an event E in Note H, specified by at most eight
witnesses using row and shift coordinates in one frame. -/
structure Marks (w : k) (x : ℕ) (o v h r₀ : RatFunc k) (W : J → Witness k k) : Prop where
  nonzero : r₀ ≠ 0
  first : v ∈ sectionPlane 0 r₀
  second : h ∈ sectionPlane 0 r₀
  independent : ∀ c : k, v ≠ RatFunc.C c * h
  o_small : o ∈ opSet w x
  v_small : v ∈ opSet w x
  h_small : h ∈ opSet w x
  r_small : ∀ i, RatFunc.C (W i).r ∈ opSet w x
  t_small : ∀ i, RatFunc.C (W i).t ∈ opSet w x
  few : Fintype.card J ≤ 8
  witnessed : Witnessed W

variable {W : J → Witness k k}
set_option maxHeartbeats 900000 in
theorem exclusion (ha : α ∈ Set.Ioc (0:ℝ) 1) (hx : 100 ≤ x) (inv : α⁻¹ ≤ (x:ℝ))
    (marks : Marks w x o v h r₀ W)
    (test : T.tests w d) (size : (T.expand w d).card ≤ 2*T.core.card)
    (hU : U ⊆ T.expand w a) (hd : a + cap x + 10 ≤ d) (p : Paint)
    (f : T.Point → ℝ) (bound : ∀ t, f t ^ 2 ≤ 1)
    (support : ∀ i, i.1 ∉ U → f i = 0) (norm : rootNorm T f ≤ 1)
    (drift : Drift T h f w (cap x) (tolerance x)) :
    mass (density T U f) (Seen (color T U o v h id p) W) < α := by
  by_contra! low
  obtain ⟨i,j,l,ij,il,paint⟩ := choose_star marks.witnessed
  let H := ↥(rowList W i j l α)
  let r : H → k := Subtype.val
  let W' := indexed W i j l α
  have nr : Function.Injective r := Subtype.val_injective
  have ij' : (W' i).r ≠ (W' j).r := indexed_ne _ _ _ _ _ ij
  have il' : (W' i).r ≠ (W' l).r := indexed_ne _ _ _ _ _ il
  have nontrivial : Nontrivial H := ⟨⟨(W' i).r,(W' j).r,ij'⟩⟩
  have hr (u : H) : RatFunc.C (r u) ∈ opSet w (x+Sc.N α+3) :=
    listed_depth marks.r_small i j l α u
  have hw (u : J) : RatFunc.C (W' u).t ∈ opSet w x := marks.t_small u
  have le : x ≤ x+Sc.N α+3 := by omega
  have room' : x+Sc.N α+3+Sc.N α+a+9 ≤ d := by
    have := scalar_bound ha hx inv
    have := seed_le_cap x
    omega
  have probes : ∀ u ∈ starRows (r (W' i).r) (r (W' j).r) (r (W' l).r) (Sc.N α),
      ∃ t, r t = u :=
    fun u hu => ⟨⟨u,listed_probe (W:=W) (i:=i) (j:=j) (l:=l) hu⟩,rfl⟩
  obtain ⟨Y,fi,S,fib,offset,many⟩ :=
    stars_profile T U o v h r p W' i j l nr marks.independent ij' il'
      paint test size hU marks.nonzero marks.first marks.second
      (opSet_mono _ le marks.o_small) (opSet_mono _ le marks.v_small)
      (opSet_mono _ le marks.h_small) hr (fun u => opSet_mono _ le (hw u)) ha room'
      probes f bound low
  have nmax : Fintype.card H ≤ P (P x) :=
    (listed_max (W:=W) i j l α).trans (card_bound ha hx inv marks.few)
  have input := afford ha hx inv (show cap x + 3 ≤ d by omega) nmax hr
    marks.o_small marks.v_small marks.h_small hw offset nr marks.few fib
  have alt : Alternatives r W' :=
    indexed_alt marks.witnessed i j l (listed_min ha ij)
  have dh : Drift T h f w (E (seed x)) (Sc.eps α (Fintype.card H)) :=
    fun t ht => (drift t ht).trans (precision ha hx inv nmax)
  exact no_abundant input test (hU.trans (expand_mono T w (by omega))) support norm dh
    marks.independent alt many

#print axioms exclusion
end ConcreteF.Row
