import ObserveCorrelation

/-! A finite distribution for the directional averaging operator. -/
open scoped Classical
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.TriEnergy.Spectral ConcreteF.TriEnergy.Tree
noncomputable section
namespace ConcreteF.Windows.Observe
set_option maxHeartbeats 700000
variable {G A I : Type*} [CommGroup G] [Fintype A] [Fintype I] {q : A → ℝ}

def coin (q : A → ℝ) : Option A → ℝ
  | none => 1/2
  | some a => (1/2)*q a

def step (x : A → G) : Option A → G
  | none => 1
  | some a => x a

theorem coin_law (hq : IsLaw q) : IsLaw (coin q) := by
  constructor
  · intro a
    cases a with
    | none => norm_num [coin]
    | some a => exact mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (hq.nn a)
  rw [Fintype.sum_option]
  simp only [coin,←Finset.mul_sum,hq.total]
  norm_num

theorem step_avg (q : A → ℝ) (x : A → G) : P (coin q) (step x) = half q x := by
  rw [half,P,Fintype.sum_option]
  simp only [coin,step,atom_one,P,smul_add,Finset.smul_sum,mul_smul]

abbrev Draw (A I : Type*) (n : ℕ) := I × I × Fin n → Option A
def draws (I : Type*) [Fintype I] (q : A → ℝ) (n : ℕ) : Draw A I n → ℝ :=
  prodLaw (fun _ => coin q)

theorem draws_law (hq : IsLaw q) (n : ℕ) : IsLaw (draws I q n) :=
  by convert (prodLaw_law (q:=fun _ : I × I × Fin n => coin q) fun _ => coin_law hq) using 1; rfl

def word (x : I → I → A → G) (n : ℕ) (a : Draw A I n) :=
  ∏ i : I × I × Fin n, step (x i.1 i.2.1) (a i)

theorem word_avg (q : A → ℝ) (x : I → I → A → G) (n : ℕ) :
    P (draws I q n) (word x n) = ∏ j, ∏ l, half q (x j l) ^ n := by
  let F := fun (i : I × I × Fin n) (a : Option A) => atom (step (x i.1 i.2.1) a)
  have eq (a : Draw A I n) : atom (word x n a) = ∏ i, F i (a i) :=
    map_prod (MonoidAlgebra.of ℝ G) _ _
  have prod : P (draws I q n) (word x n) =
      ∏ i : I × I × Fin n, P (coin q) (step (x i.1 i.2.1)) := by
    unfold P
    simp_rw [eq]
    convert (opAvg_prod (fun _ => coin q) F) using 1
    · unfold opAvg
      congr 2
      exact Subsingleton.elim _ _
    · rfl
  rw [prod]
  simp only [step_avg,Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

#print axioms word_avg
end ConcreteF.Windows.Observe
