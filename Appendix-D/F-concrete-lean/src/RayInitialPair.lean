import RayInitialDefs

/-!
# The two-ray event on the expanded table

No sampling of directions and no invariance of the coloring table is
used here. The event depends on the row alone, so one can freely add an
independent scalar without charging a factor for its support.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open RationalSections.LabelHeight (inPlane isSection onRays lin)
open ConcreteF.Final
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayLaw (Law)
noncomputable section
namespace ConcreteF.RayInitial

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {b t : ℕ} {u v : Ground} {A I : Finset Ground}

def raySet (A : Finset Ground) (u v : Ground) :=
  A.image (ray u) ∪ A.image (ray v)

theorem ray_mem (hu : RatFunc.C u ∈ opSet omegaK t)
    {s : Ground} (hs : RatFunc.C s ∈ opSet omegaK t) :
    ray u s ∈ opSet omegaK (t+2) :=
  opSet_mul (opSet_mono _ (Nat.le_succ _) hs) (opSet_sub (opSet_X _ _) hu)

theorem raySet_mem (hu : RatFunc.C u ∈ opSet omegaK t)
    (hv : RatFunc.C v ∈ opSet omegaK t)
    (dep : ∀ a ∈ A, RatFunc.C a ∈ opSet omegaK t) (le : t+2 ≤ b) :
    insert 0 (raySet A u v) ⊆ opSet omegaK b := by
  refine Finset.insert_subset (opSet_zero _ _) ?_
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    exact opSet_mono _ le (ray_mem hu (dep s hs))
  · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    exact opSet_mono _ le (ray_mem hv (dep s hs))

theorem linear (u s : Ground) : isSection (ray u s) := by
  refine ⟨s,-s*u,?_⟩
  rw [lin,ray,map_mul,map_neg]
  ring

theorem inside (A : Finset Ground) (u v : Ground) :
    inPlane (fun r : ↥(insert 0 (raySet A u v)) => r.val) := by
  refine ⟨0,1,one_ne_zero,?_⟩
  rintro ⟨r,h⟩
  refine ⟨r,?_,by simp⟩
  rcases Finset.mem_insert.mp h with e|e
  · subst r
    exact ⟨0,0,by simp [lin]⟩
  rcases Finset.mem_union.mp e with h|h
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact linear _ _
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact linear _ _

theorem two_directions (A : Finset Ground) (u v : Ground) :
    (raySet A u v : Set (RatFunc Ground)) ⊆
    onRays 0 {RatFunc.X-RatFunc.C u-0,RatFunc.X-RatFunc.C v-0} := by
  intro r hr
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,Finset.mem_insert_self _ _,s,by simp [ray]⟩
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),s,by simp [ray]⟩

theorem Euv.lone {χ : Scan} (e : Euv A u v χ) :
    Stars.lone 0 (raySet A u v) χ := by
  obtain ⟨z,clear,⟨x,hx,cx⟩,⟨y,hy,cy⟩⟩ := e
  refine ⟨z,⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),cx⟩,
    ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy),cy⟩,?_⟩
  intro r hr c
  rcases Finset.mem_union.mp hr with h|h
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (clear u (by simp) a ha c).elim
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact (clear v (by simp) a ha c).elim

variable (T : Table Ground) (p : Paint)

theorem pair_upper (test : T.tests omegaK b) (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (hu : RatFunc.C u ∈ opSet omegaK t) (hv : RatFunc.C v ∈ opSet omegaK t)
    (dep : ∀ a ∈ A, RatFunc.C a ∈ opSet omegaK t) (le : t+2 ≤ b) :
    mass (T.W (T.expand omegaK b)) (fun j =>
      Euv A u v (p.val ∘ T.χ (T.expand omegaK b) j)) ≤ 2 := by
  refine (T.expanded_le _ (fun χ => Euv A u v (p.val ∘ χ))
    (by norm_num : (0:ℝ) ≤ 1) size ?_).trans (by norm_num)
  intro g hg
  have bd := Stars.lone_bound (test g hg) T.nn p
    (y:=RatFunc.X-RatFunc.C u) (z:=RatFunc.X-RatFunc.C v)
    (raySet_mem hu hv dep le) (inside A u v) (two_directions A u v)
  exact (mass_mono T.nn fun _ e => Euv.lone e).trans bd

theorem joint_upper (H : Law Ground)
    (test : T.tests omegaK b) (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (hu : RatFunc.C u ∈ opSet omegaK t) (hv : RatFunc.C v ∈ opSet omegaK t)
    (dep : ∀ a ∈ A, RatFunc.C a ∈ opSet omegaK t) (le : t+2 ≤ b) :
    mass (weight T b H) (fun i => Euv A u v (read T b H p i)) ≤ 2 := by
  have x := RayCount.joint_mass (T.W (T.expand omegaK b)) H.p H.law.total
    (fun j => Euv A u v (p.val ∘ T.χ (T.expand omegaK b) j))
  exact x.trans_le (pair_upper T p test size hu hv dep le)

theorem loaded_upper (H : Law Ground)
    (test : T.tests omegaK b) (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (dep : ∀ a ∈ A, RatFunc.C a ∈ opSet omegaK t) (le : t+2 ≤ b)
    {a a' c c' : Ground} (inc : admitted I A H a c) :
    mass (weight T b H) (Loaded T b H p I A a a' c c') ≤ 2 := by
  have e0 : RatFunc.C (0:Ground) ∈ opSet omegaK t := by rw [map_zero]; exact opSet_zero _ _
  have e1 : RatFunc.C (1:Ground) ∈ opSet omegaK t := by rw [map_one]; exact opSet_one _ _
  exact le_trans (mass_mono (weight_nn _ _ _) fun j e => loaded_mem inc j.2 e)
    (joint_upper T p H test size e0 e1 dep le)

#print axioms pair_upper
#print axioms joint_upper
#print axioms loaded_upper
end ConcreteF.RayInitial
