import ChartCert

/-!
# Twenty-seven tricolored triangles on one chosen certificate

Every point in the four-color tests below is taken from the earlier
finite list. Only the three nonhorizontal candidate sides per triangle
need be considered. A selected side is represented as (intercept,slope).
-/

open scoped Classical
open RationalSections.LabelHeight
open ConcreteF.Final ConcreteF.Physical
noncomputable section
namespace ConcreteF.SecondChart

abbrev NineReps (k : Type*) := (Fin 3 × Fin 3) → Pt k
abbrev Pick := Fin 3 × Fin 3 × Fin 3

variable {k : Type*} [Field k] {B : Finset (Pt k)}
    {S : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}
    {r : NineReps k} {w : k} {d : ℕ}

structure FromList (B : Finset (Pt k)) (χ : RatFunc k → Fin 4) (r : NineReps k) : Prop where
  mem : ∀ i, r i ∈ B
  named : Witness (B.image sec) χ (sec ∘ r)

theorem pick_count : Fintype.card Pick = 27 := by
  simp only [Pick,Fintype.card_prod,Fintype.card_fin]

theorem reps_of_certificate (c : Cert (B.image sec) χ) :
    ∃ r, FromList B χ r := by
  obtain ⟨R,u⟩ := c
  choose r h e using fun i => Finset.mem_image.mp (u.mem i)
  have eq : sec ∘ r = R := funext e
  exact ⟨r,h,by rw [eq]; exact u⟩

def fromNine (r : NineReps k) : Finset (Pt k) := Finset.univ.image r

theorem FromList.subset (a : FromList B χ r) : fromNine r ⊆ B := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact a.mem i

theorem FromList.small (a : FromList B χ r) (short : ∀ x ∈ B, Bdd w d x) :
    ∀ i, Bdd w d (r i) :=
  fun i => short _ (a.mem i)

theorem FromList.cert (a : FromList B χ r) :
    Cert ((fromNine r).image sec) χ := by
  refine ⟨sec ∘ r, ⟨?_,a.named.color,a.named.height⟩⟩
  intro i
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem FromList.pick (a : FromList B χ r) (i : Pick) :
    Colored B χ (r (0,i.1)) (r (1,i.2.1)) (r (2,i.2.2)) :=
  ⟨a.mem _,a.mem _,a.mem _,a.named.color (0,i.1),a.named.color (1,i.2.1),
    a.named.color (2,i.2.2)⟩

theorem FromList.at_vertex (a : FromList B χ r)
    {x : Pt k} (mem : x ∈ fromNine r) (i : Fin 3) (col : χ (sec x) = i.succ) :
    ∃ j, r (i,j) = x := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp mem
  have e : u.succ = i.succ := (a.named.color (u,v)).symm.trans col
  have q : u = i := Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  exact ⟨v,by rw [q]⟩

theorem FromList.triple (a : FromList B χ r)
    {x y z : Pt k} (col : Colored (fromNine r) χ x y z) :
    ∃ i : Pick, r (0,i.1) = x ∧ r (1,i.2.1) = y ∧ r (2,i.2.2) = z := by
  obtain ⟨i,hi⟩ := a.at_vertex col.mx 0 col.cx
  obtain ⟨j,hj⟩ := a.at_vertex col.my 1 col.cy
  obtain ⟨l,hl⟩ := a.at_vertex col.mz 2 col.cz
  exact ⟨(i,j,l),hi,hj,hl⟩

theorem FromList.distinct (a : FromList B χ r)
    (inc : B.image sec ⊆ S) (rule : LinesOn S χ) :
    ∃ i : Pick, Good (r (0,i.1)) (r (1,i.2.1)) (r (2,i.2.2)) := by
  have gn := (Finset.image_mono (f := sec) a.subset).trans inc
  obtain ⟨x,y,z,hcol,hg⟩ := cert_distinct a.cert gn rule
  obtain ⟨i,hx,hy,hz⟩ := a.triple hcol
  exact ⟨i,by rwa [hx,hy,hz]⟩

theorem FromList.three (a : FromList B χ r)
    (inc : B.image sec ⊆ S) (rule : LinesOn S χ)
    (u : Pick → Pt k)
    (side : ∀ i, Side (u i) (r (0,i.1)) (r (1,i.2.1)) (r (2,i.2.2))) :
    ∃ i j l, det (u i) (u j) (u l) ≠ 0 := by
  have gn := (Finset.image_mono (f := sec) a.subset).trans inc
  have chosen (x y z : Pt k) (col : Colored (fromNine r) χ x y z) :
      ∃ v, (∃ i, u i = v) ∧ Side v x y z := by
    obtain ⟨i,rfl,rfl,rfl⟩ := a.triple col
    exact ⟨_,⟨_,rfl⟩,side i⟩
  obtain ⟨_,_,_,⟨i,rfl⟩,⟨j,rfl⟩,⟨l,rfl⟩,h⟩ :=
    nonconcurrent a.cert gn rule (G := fun v => ∃ i, u i = v) chosen
  exact ⟨i,j,l,h⟩

#print axioms reps_of_certificate
#print axioms FromList.distinct
#print axioms FromList.three
end ConcreteF.SecondChart
