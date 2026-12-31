import VecTreeMatch
import SpectralR

/-!
# Products of the lifted amplitude averages

We average over all three amplitude draws without conditioning on the
accuracy of the coupling. At an untied coordinate either the anchor
was largest (contribution one), or two *different* amplitude draws
supply a numerator and a denominator. All three possible choices give
the same operator R.
-/

open scoped Classical BigOperators
open ConcreteF.Final
open ConcreteF.TriEnergy.Spectral
noncomputable section
namespace ConcreteF.TriEnergy.Tree
variable {G A S : Type*} [CommGroup G] [Fintype A] [Fintype S]

def prodLaw (q : S → A → ℝ) (f : S → A) : ℝ := ∏ v, q v (f v)

theorem prodLaw_law {q : S → A → ℝ} (pq : ∀ v, IsLaw (q v)) : IsLaw (prodLaw q) := by
  refine ⟨fun f => Finset.prod_nonneg (fun v _ => (pq v).nn (f v)),?_⟩
  unfold prodLaw
  rw [← Fintype.prod_sum (κ := fun _ : S => A) q]
  simp only [fun v => (pq v).total,Finset.prod_const_one]

def opAvg (q : A → ℝ) (f : A → Op G) : Op G := ∑ a, q a • f a

theorem opAvg_const {q : A → ℝ} (pq : IsLaw q) (z : Op G) :
    opAvg q (fun _ => z) = z := by rw [opAvg,← Finset.sum_smul,pq.total,one_smul]

theorem opAvg_left (q : A → ℝ) (b : Op G) (f : A → Op G) :
    opAvg q (fun a => b * f a) = b * opAvg q f := by
  simp only [opAvg,Finset.mul_sum,mul_smul_comm]

theorem opAvg_right (q : A → ℝ) (f : A → Op G) (b : Op G) :
    opAvg q (fun a => f a * b) = opAvg q f * b := by
  simp only [opAvg,Finset.sum_mul,smul_mul_assoc]

theorem opAvg_prod (q : S → A → ℝ) (f : S → A → Op G) :
    opAvg (prodLaw q) (fun y => ∏ v, f v (y v)) = ∏ v, opAvg (q v) (f v) := by
  unfold opAvg prodLaw
  rw [Fintype.prod_sum (κ := fun _ : S => A) (fun v a => q v a • f v a)]
  apply Finset.sum_congr rfl
  intro y _
  suffices ∀ s : Finset S, (∏ v ∈ s, q v (y v)) • (∏ v ∈ s, f v (y v)) =
      ∏ v ∈ s, q v (y v) • f v (y v) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h,Finset.prod_insert h,← ih,
      smul_mul_assoc,mul_smul_comm,mul_smul]

theorem opAvg_apply_pair {k : Type*} [Field k] (T : Table k) (D : G →* Posn k)
    (q : A → ℝ) (f : A → Op G) {b : T.Point → ℝ} (hb : FiniteVec T b) :
    pair T (applyOp T D (opAvg q f) b) b =
      wgt q (fun a => pair T (applyOp T D (f a) b) b) := by
  rw [opAvg,apply_sum,pair_sum_left T _ (f := fun a => applyOp T D (q a • f a) b)
    (fun _ => apply_finite T D _ hb)]
  simp only [map_smul,LinearMap.smul_apply,pair_smul_left,wgt]

def ratioOne (x : A → G) (s : Fin 3) (a b c : A) : G :=
  if s = 0 then (x c)⁻¹ * x b
  else if s = 1 then (x a)⁻¹ * x b
  else (x c)⁻¹ * x a

theorem opAvg_ratioOne {q : A → ℝ} (pq : IsLaw q) (x : A → G) (s : Fin 3) :
    opAvg q (fun a => opAvg q (fun b => opAvg q (fun c => atom (ratioOne x s a b c)))) =
      Spectral.R q x := by
  by_cases n : s = 0
  · simp only [ratioOne,n,if_true,atom_mul,opAvg_right,opAvg_left,opAvg_const pq]
    rfl
  by_cases m : s = 1
  · simp only [ratioOne,m,if_true,one_ne_zero,if_false,atom_mul,opAvg_const pq,opAvg_left,opAvg_right]
    rfl
  simp only [ratioOne,n,m,if_false,atom_mul,opAvg_right,opAvg_left,opAvg_const pq]
  rfl

def ratioMany (x : S → A → G) (L : Finset S)
    (s : S → Fin 3) (u : S → G) (a b c : S → A) : G :=
  ∏ v, if v ∈ L then 1 else u v * ratioOne (x v) (s v) (a v) (b v) (c v)

theorem opAvg_ratioSite {q : A → ℝ} (pq : IsLaw q) (x : A → G) (s : Fin 3)
    (u : G) (p : Prop) [Decidable p] :
    opAvg q (fun a => opAvg q (fun b => opAvg q (fun c =>
      atom (if p then 1 else u * ratioOne x s a b c)))) =
      if p then 1 else atom u * Spectral.R q x := by
  by_cases h : p
  · simp only [h,if_true,atom_one,opAvg_const pq]
  simp only [h,if_false,atom_mul,opAvg_left,opAvg_ratioOne pq]

theorem opAvg_ratioMany {q : S → A → ℝ} (pq : ∀ v, IsLaw (q v)) (x : S → A → G)
    (L : Finset S) (s : S → Fin 3) (u : S → G) :
    opAvg (prodLaw q) (fun a => opAvg (prodLaw q) (fun b =>
      opAvg (prodLaw q) (fun c => atom (ratioMany x L s u a b c)))) =
        (∏ v ∈ Finset.univ \ L, atom (u v)) * K q x L := by
  let F (v : S) (a b c : A) := atom (if v ∈ L then (1:G) else u v * ratioOne (x v) (s v) a b c)
  have atom_prod (a b c : S → A) :
      atom (ratioMany x L s u a b c) = ∏ v, F v (a v) (b v) (c v) := by
    unfold ratioMany atom F
    rw [map_prod]
    rfl
  simp only [atom_prod]
  have L1 (a b : S → A) :
      opAvg (prodLaw q) (fun c => ∏ v, F v (a v) (b v) (c v)) =
        ∏ v, opAvg (q v) (F v (a v) (b v)) :=
    opAvg_prod q (fun v => F v (a v) (b v))
  have L2 (a : S → A) :
      opAvg (prodLaw q) (fun b => ∏ v, opAvg (q v) (F v (a v) (b v))) =
        ∏ v, opAvg (q v) (fun b => opAvg (q v) (F v (a v) b)) :=
    opAvg_prod q (fun v b => opAvg (q v) (F v (a v) b))
  simp only [L1,L2]
  rw [opAvg_prod q (fun v a => opAvg (q v) (fun b => opAvg (q v) (F v a b)))]
  have piece (v : S) :
      opAvg (q v) (fun a => opAvg (q v) (fun b => opAvg (q v) (F v a b))) =
        if v ∈ L then 1 else atom (u v) * Spectral.R (q v) (x v) :=
    opAvg_ratioSite (pq v) (x v) (s v) (u v) _
  simp only [piece]
  rw [K, ← Finset.prod_mul_distrib]
  have eq : Finset.univ \ L = Finset.univ.filter (fun v : S => v ∉ L) := by
    ext; simp
  rw [eq,Finset.prod_filter]
  exact Finset.prod_congr rfl fun v _ => by by_cases h : v ∈ L <;> simp [h]

#print axioms opAvg_ratioOne
#print axioms opAvg_ratioMany
end ConcreteF.TriEnergy.Tree
