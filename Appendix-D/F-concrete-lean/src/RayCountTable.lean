import RayCountMotion
import RayCountRatio
import RayInitialPair

/-!
# The two-ray count on the common expanded table

This module specializes the abstract count to the scalar product rows,
the canonical marks a(t−d), and the moves gᵤᵥ of Note D.
-/
open scoped Classical BigOperators
open RationalSections.LabelHeight (sectionPlane lin)
open RationalSections.Compactness (Paint)
open ConcreteF.Final
open ConcreteF.MoveVertex (ray)
open ConcreteF.RayInitial
open ConcreteF.RayLaw (Law)
noncomputable section
namespace ConcreteF.RayCount
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

abbrev RichTest := Fin 4 → Ground → (Ground → Fin 4) → Prop

variable {V A : Finset Ground} {e a b : ℕ}
  (T : Table Ground) (H : Law Ground) (p : Paint) (R : RichTest)

def richAt (b : ℕ) (color : Fin 4) (j : Rows T b H) (u : Ground) :=
  R color j.2.val (fun s => read T b H p j (ray u s))

def chosen (V A : Finset Ground) (b : ℕ) (color : Fin 4)
    (i : Rows T b H) (u : ↥V) :=
  read T b H p i 0 = 1 ∧ clearOn V A (read T b H p i) ∧ richAt T H p R b color i u.val

def indices (V : Finset Ground) :=
  Finset.univ.image (fun t : ↥V × ↥V × ↥V => idx t.1.val t.2.1.val t.2.2.val)

theorem idx_mem (u v l : ↥V) : idx u.val v.val l.val ∈ indices V :=
  Finset.mem_image.mpr ⟨(u,v,l),Finset.mem_univ _,rfl⟩

theorem idx_depth (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e) :
    ∀ i ∈ indices V, RatFunc.C i ∈ opSet omegaK (e+2) := by
  intro i hi
  obtain ⟨⟨u,v,l⟩,_,rfl⟩ := Finset.mem_image.mp hi
  simp only [idx,map_div₀,map_sub]
  exact opSet_div (opSet_sub (dirs _ l.property) (dirs _ u.property))
    (opSet_sub (dirs _ v.property) (dirs _ u.property))

def embeddings (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e) (room : e+2+a+4 ≤ b)
    (u v : ↥V) : Rows T a H ↪ Rows T b H :=
  lift T (↥H.support) (dirs _ u.property) (dirs _ v.property) room

theorem read_move (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e) (room : e+2+a+4 ≤ b)
    (u v : ↥V) (ne : u ≠ v) (i : Rows T a H) (l s : Ground) :
    read T b H p (embeddings T H dirs room u v i) (ray l s) =
      read T a H p i (ray (idx u.val v.val l) s) :=
  congrArg p.val (lift_ray T _ _ room i l s (fun h => ne (Subtype.ext h)))

theorem rich_move (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e) (room : e+2+a+4 ≤ b)
    (u v : ↥V) (ne : u ≠ v) (i : Rows T a H) (l : Ground) (color : Fin 4) :
    richAt T H p R b color (embeddings T H dirs room u v i) l =
      richAt T H p R a color i (idx u.val v.val l) :=
  congrArg (R color i.2.val) (funext (read_move T H p dirs room u v ne i l))

theorem chosen_cover (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (room : e+2+a+4 ≤ b)
    (u v : ↥V) (i : Rows T a H) (ne : u ≠ v)
    (zero : read T a H p i 0 = 1)
    (clear : clearOn (indices V) A (read T a H p i))
    (rc : richAt T H p R a 2 i 0) (rd : richAt T H p R a 3 i 1) :
    chosen T H p R V A b 2 (embeddings T H dirs room u v i) u ∧
      chosen T H p R V A b 3 (embeddings T H dirs room u v i) v := by
  have z : read T b H p (embeddings T H dirs room u v i) 0 = 1 :=
    (congrArg p.val (lift_zero T (dirs _ u.property) (dirs _ v.property) room i)).trans zero
  have c : clearOn V A (read T b H p (embeddings T H dirs room u v i)) := by
    intro l hl s hs
    rw [read_move T H p dirs room u v ne]
    exact clear _ (idx_mem u v ⟨l,hl⟩) _ hs
  have dn : v.val-u.val ≠ 0 := sub_ne_zero.mpr (fun h => ne (Subtype.ext h.symm))
  refine ⟨⟨z,c,?_⟩,⟨z,c,?_⟩⟩
  · rw [rich_move T H p R dirs room u v ne,show idx u.val v.val u.val = 0 by simp [idx]]
    exact rc
  · rw [rich_move T H p R dirs room u v ne,show idx u.val v.val v.val = 1 by
      exact div_self dn]
    exact rd

theorem hits (test : T.tests omegaK b) (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (amp : ∀ x ∈ A, RatFunc.C x ∈ opSet omegaK e) (room : e+2 ≤ b)
    (witness : ∀ c h f, R c h f → ∃ s ∈ A, f s = c) :
    RayHits (weight T b H) (chosen T H p R V A b 2) (chosen T H p R V A b 3) := by
  let f : ↥V → Finset (RatFunc Ground) := fun u => A.image (ray u.val)
  let dir : ↥V → RatFunc Ground := fun u => RatFunc.X - RatFunc.C u.val
  have o : (0 : RatFunc Ground) ∈ sectionPlane 0 1 :=
    ⟨0,⟨0,0,by simp [lin]⟩,by simp⟩
  refine on_table T test size p 0 1 0 one_ne_zero (opSet_zero _ _) o f dir
    ?_ ?_ ?_ H.p H.law.nn H.law.total _ _ ?_ ?_ ?_
  · intro i y hy
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    exact opSet_mono _ room (RayInitial.ray_mem (dirs _ i.property) (amp _ hs))
  · intro i y hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨ray i.val s,RayInitial.linear i.val s,by simp⟩
  · intro i y hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨s,by simp [dir,ray]⟩
  · intro i u cu
    refine ⟨cu.1,?_⟩
    intro v y hy ey
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    exact (cu.2.1 v.val v.property s hs ey).elim
  · intro i u cu
    obtain ⟨s,hs,c⟩ := witness 2 _ _ cu.2.2
    exact ⟨_,Finset.mem_image_of_mem _ hs,c⟩
  · intro i v dv
    obtain ⟨s,hs,c⟩ := witness 3 _ _ dv.2.2
    exact ⟨_,Finset.mem_image_of_mem _ hs,c⟩

/-- End of Note D §6 in the canonical chart and actual expanded rows.
The two Controlled hypotheses are the eligible-count and exceptional-set
estimates on the source rows. No separate transport hypotheses are needed. -/
theorem table_contradiction (test : T.tests omegaK b)
    (size : (T.expand omegaK b).card ≤ 2*T.core.card)
    (dirs : ∀ x ∈ V, RatFunc.C x ∈ opSet omegaK e)
    (amp : ∀ x ∈ A, RatFunc.C x ∈ opSet omegaK e)
    (room : e+2+a+4 ≤ b)
    (witness : ∀ c h f, R c h f → ∃ s ∈ A, f s = c)
    (W : Rows T a H → Prop)
    (enter : ∀ j, W j → read T a H p j 0 = 1 ∧
       clearOn (indices V) A (read T a H p j) ∧
       richAt T H p R a 2 j 0 ∧ richAt T H p R a 3 j 1)
    {q δ κ : ℝ} {M : ℕ} (hN : 2 ≤ V.card)
    (hq : 0 ≤ q) (d : 0 ≤ δ) (hp : 0 ≤ κ)
    (mp : 0 < M) (mb : 128 ≤ (M:ℝ)*q)
    (gap : 2*δ+4*κ < q/(8*(M:ℝ)))
    (lo : q/2 ≤ mass (weight T a H) W) (hi : mass (weight T a H) W ≤ 2)
    {ec ed : Rows T a H → Ground → Prop}
    (ct : Controlled true V (weight T a H) W (richAt T H p R a 2) ec δ κ)
    (dt : Controlled false V (weight T a H) W (richAt T H p R a 3) ed δ κ) :
    False := by
  let _ : Nonempty ↥V := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
    exact ⟨⟨x,hx⟩⟩
  refine compare (weight_nn T b H) (weight_nn T a H) W
    (chosen T H p R V A b 2) (chosen T H p R V A b 3)
    (embeddings T H dirs room) (fun _ _ _ _ => rfl) hN hq d hp mp mb gap lo hi
    ?_ (hits T H p R test size dirs amp (by omega) witness) ct dt ?_ ?_
  · intro u v j ne ok
    obtain ⟨z,c,r,s⟩ := enter j ok
    exact chosen_cover T H p R dirs room u v j ne z c r s
  · intro u v l j ne _ h
    exact (rich_move T H p R dirs room u v ne j l.val 2).mp h.2.2
  · intro u v l j ne _ h
    exact (rich_move T H p R dirs room u v ne j l.val 3).mp h.2.2

#print axioms table_contradiction
#print axioms rich_move
#print axioms chosen_cover
#print axioms hits
end ConcreteF.RayCount
