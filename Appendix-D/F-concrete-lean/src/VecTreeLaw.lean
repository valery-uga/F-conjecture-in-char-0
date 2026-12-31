import VecTreeDefs

/-!
# Independent draws of a coupled finite law
-/
open scoped Classical BigOperators
open ConcreteF.Final
noncomputable section
namespace ConcreteF.TriEnergy.Tree

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {q : A → ℝ} {p : B → ℝ}

def tensor (q : A → ℝ) (p : B → ℝ) (x : A × B) := q x.1 * p x.2

theorem tensor_law (hq : IsLaw q) (hp : IsLaw p) : IsLaw (tensor q p) := by
  refine ⟨fun x => mul_nonneg (hq.nn _) (hp.nn _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [tensor,← Finset.mul_sum,hp.total,mul_one,hq.total]

theorem tensor_wgt (q : A → ℝ) (p : B → ℝ) (f : A × B → ℝ) :
    wgt (tensor q p) f = wgt q (fun a => wgt p (fun b => f (a,b))) := by
  rw [wgt,Fintype.sum_prod_type]
  simp only [tensor,wgt,Finset.mul_sum,mul_assoc]

theorem tensor_av (q : A → ℝ) (p : B → ℝ) (f : A × B → A × B → A × B → ℝ) :
    av (tensor q p) (tensor q p) (tensor q p) f =
      av q q q (fun a b c => av p p p (fun x y z => f (a,x) (b,y) (c,z))) := by
  unfold av
  simp only [tensor_wgt]
  apply wgt_congr
  intro a
  rw [swap p q]
  apply wgt_congr
  intro b
  rw [swap q p]
  apply wgt_congr
  intro c
  exact swap p q _

def triple (q : A → ℝ) := tensor q (tensor q q)

theorem triple_law (hq : IsLaw q) : IsLaw (triple q) := tensor_law hq (tensor_law hq hq)

theorem av_eq (q : A → ℝ) (f : A → A → A → ℝ) :
    av q q q f = wgt (triple q) (fun r => f r.1 r.2.1 r.2.2) := by
  simp only [av,triple,tensor_wgt]

theorem abs_wgt (hq : IsLaw q) (f : A → ℝ) :
    |wgt q f| ≤ wgt q (fun a => |f a|) := by
  unfold wgt
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,abs_of_nonneg (hq.nn _)]

theorem wgt_sub (q : A → ℝ) (f g : A → ℝ) :
    wgt q (fun a => f a - g a) = wgt q f - wgt q g := by
  simp only [wgt,mul_sub,Finset.sum_sub_distrib]

theorem abs_av_diff (hq : IsLaw q) (f g : A → A → A → ℝ) :
    |av q q q f - av q q q g| ≤ av q q q (fun a b c => |f a b c - g a b c|) := by
  rw [av_eq,av_eq,av_eq,← wgt_sub]
  exact abs_wgt (triple_law hq) _

theorem av_map {r : A → B} (marg : ∀ f, wgt q (fun a => f (r a)) = wgt p f)
    (f : B → B → B → ℝ) :
    av q q q (fun a b c => f (r a) (r b) (r c)) = av p p p f := by
  unfold av
  rw [← marg (fun a => wgt p fun b => wgt p fun c => f a b c)]
  apply wgt_congr
  intro a
  rw [← marg (fun b => wgt p fun c => f (r a) b c)]
  apply wgt_congr
  intro b
  exact marg (f (r a) (r b))

/-- A single-draw coupling. Its only tolerance is the mass on which
the relation between the scalar and the target fails. -/
structure Coupling (q : A → ℝ) (p : B → ℝ) (good : A → B → Prop) (t : ℝ) where
  joint : A × B → ℝ
  law : IsLaw joint
  scalar : ∀ f, wgt joint (fun x => f x.1) = wgt q f
  target : ∀ f, wgt joint (fun x => f x.2) = wgt p f
  cost : mass joint (fun x => ¬good x.1 x.2) ≤ t

theorem Coupling.estimate {good : A → B → Prop} {t : ℝ} (c : Coupling q p good t)
    (ht : 0 ≤ t) (clean : B → B → B → Prop)
    (tie : av p p p (fun x y z => flag (¬clean x y z)) ≤ t/4)
    (F : A → A → A → ℝ) (H : B → B → B → ℝ)
    (fb : ∀ a b d, |F a b d| ≤ 1) (hb : ∀ x y z, |H x y z| ≤ 1)
    (close : ∀ a b d x y z, good a x → good b y → good d z → clean x y z →
      |F a b d - H x y z| ≤ 2*t) :
    |av q q q F - av p p p H| ≤ 9*t := by
  let err (a : A × B) := flag (¬good a.1 a.2)
  let X (a b d : A × B) := F a.1 b.1 d.1
  let Y (a b d : A × B) := H a.2 b.2 d.2
  let Z (a b d : A × B) := flag (¬clean a.2 b.2 d.2)
  have bound (a b d : A × B) :
      |X a b d - Y a b d| ≤ 2*t + 2*(err a + err b + err d + Z a b d) := by
    have hi : |X a b d - Y a b d| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (fb _ _ _) (hb _ _ _)).trans_eq (by norm_num))
    have ea : 0 ≤ err a := flag_nn _
    have eb : 0 ≤ err b := flag_nn _
    have ed : 0 ≤ err d := flag_nn _
    have ez : 0 ≤ Z a b d := flag_nn _
    by_cases ga : good a.1 a.2
    · by_cases gb : good b.1 b.2
      · by_cases gd : good d.1 d.2
        · by_cases ok : clean a.2 b.2 d.2
          · exact (close _ _ _ _ _ _ ga gb gd ok).trans (le_add_of_nonneg_right (by positivity))
          · have qz : Z a b d = 1 := flag_true ok
            linarith only [hi,ea,eb,ed,ht,qz]
        · have qd : err d = 1 := flag_true gd
          linarith only [hi,ea,eb,ez,ht,qd]
      · have qb : err b = 1 := flag_true gb
        linarith only [hi,ea,ed,ez,ht,qb]
    · have qa : err a = 1 := flag_true ga
      linarith only [hi,eb,ed,ez,ht,qa]
  rw [← av_map (r := Prod.fst) c.scalar F,← av_map (r := Prod.snd) c.target H]
  refine ((abs_av_diff c.law X Y).trans (av_mono c.law c.law c.law bound)).trans ?_
  have hz : av c.joint c.joint c.joint Z ≤ t/4 :=
    (av_map (r := Prod.snd) c.target (fun x y z => flag (¬clean x y z))).trans_le tie
  have he : wgt c.joint err ≤ t := c.cost
  simp only [av,wgt_add,mul_wgt,c.law.const] at hz ⊢
  linarith only [he,hz,ht]

#print axioms tensor_av
#print axioms Coupling.estimate
end ConcreteF.TriEnergy.Tree
