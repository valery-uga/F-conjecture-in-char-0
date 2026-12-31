import VecTreeDefs

/-!
# An adaptive finite tree, with every offer indexed

The state W can store an arithmetic window and all earlier data.
Each child is told only the preceding returns. Extra tests at a node
can be specified after all of its children's scalar lists are known.
There is no table, minimizing vector or weight in the construction.
-/

open scoped Classical
noncomputable section
namespace ConcreteF.TriEnergy.Tree

universe u
variable {G W J N M : Type*} [Group G]

theorem Reaches.map {o : N → Offer G J} {p : M → Offer G J}
    (e : N → M) (eq : ∀ i, p (e i) = o i)
    {n : ℕ} {L : Finset G} (h : Reaches o n L) : Reaches p n L := by
  induction n generalizing L with
  | zero => exact h
  | succ n ih =>
    obtain ⟨i,rfl,hc,hl⟩ := h
    rw [Reaches]
    exact ⟨e i,by rw [eq],by rw [eq]; exact ih hc,fun j => by rw [eq]; exact ih (hl j)⟩

/-- At height n+1 the root is followed by one block of n-level labels
for each of the center child and the J other children. -/
def Node (J : Type u) : ℕ → Type u
  | 0 => PEmpty
  | n+1 => Option (Option J × Node J n)

instance nodeFintype [Fintype J] (n : ℕ) : Fintype (Node J n) := by
  induction n with
  | zero => rw [Node]; infer_instance
  | succ n ih =>
    rw [Node]
    exact inferInstance

theorem node_count [Fintype J] (n : ℕ) :
    Fintype.card (Node J n) * Fintype.card J + 1 = (1 + Fintype.card J)^n := by
  induction n with
  | zero =>
    have c : Fintype.card (Node J 0) = 0 := by
      let _ : IsEmpty (Node J 0) := ⟨fun x => PEmpty.elim x⟩
      exact Fintype.card_eq_zero
    simp [c]
  | succ n ih =>
    have e : Node J (n+1) ≃ Option (Option J × Node J n) := Equiv.refl _
    rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_prod, Fintype.card_option,
      pow_succ, ← ih]
    ring

structure Reply (G : Type*) [Group G] where
  set : Finset G
  one : 1 ∈ set

structure Packet (G J W : Type*) [Group G] (n : ℕ) where
  result : Reply G
  offers : Node J n → Offer G J
  states : Node J n → W

/-- The offer of a window and its center is followed by sequential
requests. Their order is represented by a finite linearly ordered type.
The final list of external and auxiliary tests is allowed to depend on
the entire tuple of returned sets. -/
structure Program (G J W : Type*) [Group G] [LinearOrder J] where
  first : W → W
  next : W → Reply G → (j : J) → ((l : J) → l < j → Reply G) → W
  extra : W → Reply G → (J → Reply G) → Finset G

namespace Program
variable [LinearOrder J] [Fintype J] (P : Program G J W) {n : ℕ}

def assemble (s : W) (c : Reply G) (v : J → Reply G) : Offer G J where
  center := c.set
  lists j := (v j).set
  tests := (P.extra s c v ∪ c.set) ∪ Finset.univ.biUnion fun j => (v j).set
  hasOne := c.one
  listOne j := (v j).one
  center_test _ h := Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
  list_test j _ h := Finset.mem_union.mpr
    (.inr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩))

def children (s : W) (c : Reply G) (below : W → Packet G J W n) :
    J → Packet G J W n :=
  (wellFounded_lt : WellFounded ((· < ·) : J → J → Prop)).fix fun j prev =>
    below (P.next s c j (fun l hl => (prev l hl).result))

theorem children_eq (s : W) (c : Reply G) (below : W → Packet G J W n) (j : J) :
    P.children s c below j =
      below (P.next s c j (fun l _ => (P.children s c below l).result)) := by
  rw [children,WellFounded.fix_eq]

def step (s : W) (c : Packet G J W n) (b : J → Packet G J W n) :
    Packet G J W (n+1) :=
  let top := P.assemble s c.result (fun j => (b j).result)
  { result := ⟨top.output,top.output_one⟩
    offers := fun x => match (show Option (Option J × Node J n) from x) with
      | none => top
      | some (none,r) => c.offers r
      | some (some j,r) => (b j).offers r
    states := fun x => match (show Option (Option J × Node J n) from x) with
      | none => s
      | some (none,r) => c.states r
      | some (some j,r) => (b j).states r }

def build : (n : ℕ) → W → Packet G J W n
  | 0, _ => ⟨⟨{1},Finset.mem_singleton_self 1⟩,fun x => PEmpty.elim x,fun x => PEmpty.elim x⟩
  | n+1, s =>
    let center := build n (P.first s)
    P.step s center (P.children s center.result (build n))

theorem step_reaches (s : W) (c : Packet G J W n) (b : J → Packet G J W n)
    (hc : Reaches c.offers n c.result.set)
    (hb : ∀ j, Reaches (b j).offers n (b j).result.set) :
    Reaches (P.step s c b).offers (n+1) (P.step s c b).result.set := by
  rw [Reaches]
  refine ⟨(show Node J (n+1) from none),rfl,?_,?_⟩
  · exact Reaches.map (fun i => some (none,i)) (fun _ => rfl) hc
  intro j
  exact Reaches.map (fun i => some (some j,i)) (fun _ => rfl) (hb j)

theorem reaches (n : ℕ) (s : W) :
    Reaches (P.build n s).offers n (P.build n s).result.set := by
  induction n generalizing s with
  | zero => exact (P.build 0 s).result.one
  | succ n ih =>
    rw [build]
    apply step_reaches
    · exact ih _
    intro j
    rw [children_eq]
    exact ih _

end Program

#print axioms node_count
#print axioms Program.children_eq
#print axioms Program.reaches
end ConcreteF.TriEnergy.Tree
