import VecClipPool
import CRTDepth

/-!
# Explicit disjoint-place lists over the specified cyclotomic field

The two lists are the images of all scalar parameters of bounded depth
inside the respective windows. Their construction is independent of the
table and of the choice of test vectors. It uses the same width denominator
for both lists; taking a larger denominator refines any finitely many
prescribed positive widths.
-/

open scoped Classical
open RationalSections.Localization (AllPlaces PrimeOf placeNorm)
open ConcreteF.Final ConcreteF.Motions ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy

variable {k : Type*} [Field k]
    {I J C I' J' : Finset (Posn k)} {τ δ u η : ℝ}
    {T : Table k} {W : T.Active → Prop}

theorem DisjointTest.mono (h : DisjointTest T W I J τ δ u)
    (hi : I ⊆ I') (hj : J ⊆ J') : DisjointTest T W I' J' τ δ u :=
  fun f g hf hg nf ng bf bg df dg =>
    h f g hf hg nf ng bf bg (fun _ ha => df _ (hi ha)) (fun _ ha => dg _ (hj ha))

variable (act : Ground → Posn Ground)
    (S U : Finset (AllPlaces Ground)) {d n b t x : ℕ}

/-- All translations whose scalar has depth ≤ d and norm ≤ 1/b on S. -/
def placeShifts (d b : ℕ) : Finset (Posn Ground) :=
  (((opSet omegaK d).preimage RatFunc.C RatFunc.C_injective.injOn).filter
    (fun y => ∀ v ∈ S, placeNorm v y ≤ (b : ℝ)⁻¹)).image act

theorem placeShifts_mem {g : Posn Ground} :
    g ∈ placeShifts act S d b ↔
    ∃ y : Ground, RatFunc.C y ∈ opSet omegaK d ∧
      (∀ v ∈ S, placeNorm v y ≤ (b:ℝ)⁻¹) ∧ act y = g := by
  simp only [placeShifts,Finset.mem_image,Finset.mem_filter,Finset.mem_preimage,and_assoc]

theorem placeShifts_small {m : ℕ}
    (bound : ∀ y : Ground, RatFunc.C y ∈ opSet omegaK d → small omegaK m (act y)) :
    ∀ a ∈ placeShifts act S d b, small omegaK m a := by
  intro a ha
  obtain ⟨y,hy,_,rfl⟩ := (placeShifts_mem _ _).mp ha
  exact bound _ hy

theorem splitPool_range (zero : act 0 = 1) (add : ∀ a b, act (a+b) = act a * act b)
    (n : ℕ) (g : Posn Ground) (hg : g ∈ splitPool (placeShifts act S d b) n) :
    ∃ y : Ground, RatFunc.C y ∈ opSet omegaK (d+n) ∧
      (∀ v ∈ S, placeNorm v y ≤ 2^n * (b:ℝ)⁻¹) ∧ act y = g := by
  induction n generalizing g with
  | zero =>
    rw [splitPool] at hg
    rcases Finset.mem_insert.mp hg with rfl|h
    · refine ⟨0,?_,?_,zero⟩
      · rw [map_zero]
        exact opSet_zero _ _
      · intro v _
        rw [map_zero]
        positivity
    · simpa using (placeShifts_mem _ _).mp h
  | succ n ih =>
    rw [splitPool] at hg
    obtain ⟨a,ha,b',hb,rfl⟩ := Finset.mem_image₂.mp hg
    obtain ⟨p,hp,bp,rfl⟩ := ih _ ha
    obtain ⟨q,hq,bq,rfl⟩ := ih _ hb
    refine ⟨p+q,?_,?_,add p q⟩
    · rw [map_add]
      exact opSet_add hp hq
    · intro v hv
      apply ((placeNorm v).add_le _ _).trans
      apply (add_le_add (bp _ hv) (bq _ hv)).trans_eq
      rw [pow_succ]
      ring

theorem splitPool_window (zero : act 0 = 1) (add : ∀ a b, act (a+b) = act a * act b)
    (hb : 0 < b) (n : ℕ) :
    splitPool (placeShifts act S d (b*2^n)) n ⊆ placeShifts act S (d+n) b := by
  intro g hg
  obtain ⟨y,hy,small,rfl⟩ := splitPool_range act S zero add n g hg
  apply (placeShifts_mem _ _).mpr
  refine ⟨y,hy,fun v hv => (small v hv).trans_eq ?_,rfl⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h : (0:ℝ) < (b:ℝ) := Nat.cast_pos.mpr hb
  field_simp

/-- The height of the averaging recursion fits inside the original
size parameter. So the inverse precision b·2^n is within P(x). -/
theorem isolation_precision (hx : 2 ≤ x) (hb : b ≤ x) (hn : n ≤ x) :
    b*2^n ≤ P x := by
  have h : x+x ≤ x^20 := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < x by omega) (by decide : 2 ≤ 20))
    nlinarith
  calc
    _ ≤ 2^x * 2^x := Nat.mul_le_mul (hb.trans Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide) hn)
    _ = 2^(x+x) := (Nat.pow_add _ _ _).symm
    _ ≤ 2^(x^20) := Nat.pow_le_pow_right (by decide) h
    _ ≤ 2^(2^(x^20)) := Nat.lt_two_pow_self.le
    _ ≤ P x := Nat.lt_two_pow_self.le

/-- Each tested parameter splits into a shift in the first window and a
commuting shift in the second, including when a window is unrestricted. -/
theorem placeShifts_factor (add : ∀ a b, act (a+b) = act a * act b)
    (disj : Disjoint S U) (ht : primeP ≤ t) (tx : t ≤ x)
    (hb : 0 < b) (bx : b ≤ x) (hn : n ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S ∪ U → Ideal.absNorm v.asIdeal ≤ P x)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK t) :
    ∀ c ∈ Z.image act,
      ∃ a ∈ placeShifts act S (E x) (b*2^n),
      ∃ y ∈ placeShifts act U (E x+n+1) b,
        c = a*y ∧ ∀ r ∈ placeShifts act S (E x) (b*2^n), Commute y r := by
  intro c hc
  obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hc
  have hx : 2 ≤ x := primeP_prime.two_le.trans (ht.trans tx)
  obtain ⟨a,y,split,ma,my,sa,sy⟩ := CRT.split_step ht tx
    (show 0 < b*2^n by positivity) (isolation_precision hx bx hn) S U disj cap (hz z hz')
  refine ⟨act a,(placeShifts_mem _ _).mpr ⟨a,ma,fun _ hv => (sa _ hv).le,rfl⟩,act y,
    (placeShifts_mem _ _).mpr ⟨y,opSet_mono _ (by omega) my,?_,rfl⟩,
    split ▸ add _ _,?_⟩
  · intro v hv
    have le : b ≤ b*2^n := Nat.le_mul_of_pos_right _ (by positivity)
    exact (sy _ hv).le.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Nat.cast_le.mpr le))
  · intro r hr
    obtain ⟨p,_,_,rfl⟩ := (placeShifts_mem _ _).mp hr
    change act y * act p = act p * act y
    rw [← add,← add,add_comm]

theorem separation_depth (hx : primeP ≤ x) (hn : n ≤ x) :
    E x + n + 1 ≤ E (E x) := by
  have a : 2 ≤ E x := primeP_prime.two_le.trans (hx.trans (E.grows _))
  have base := CRT.Within.start a (le_refl (E x))
  exact ((base.add (CRT.Within.start a (hn.trans (E.grows _)))).add
    (CRT.Within.start a (show 1 ≤ E x by omega))).pay a

set_option maxHeartbeats 600000 in
/-- The disjoint-place bound (6) derived from (5). Both lists are
fixed for every table satisfying the stated translation estimate. -/
theorem disjoint_ground (zero : act 0 = 1) (add : ∀ a b, act (a+b) = act a * act b)
    (disj : Disjoint S U) (ht : primeP ≤ t) (tx : t ≤ x) (hb : 0 < b) (bx : b ≤ x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S ∪ U → Ideal.absNorm v.asIdeal ≤ P x)
    {Z : Finset Ground} (hz : ∀ z ∈ Z, RatFunc.C z ∈ opSet omegaK t)
    (htau : 0 < τ) (htau1 : τ ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < η)
    (hn : Tree.levels (separationError τ δ η/2) ≤ x)
    (B : Table Ground) (F : B.Active → Prop)
    (ex : TranslationExclusion B F (Z.image act) ((δ/4)*(separationLevel τ δ)^2) η) :
    DisjointTest B F (placeShifts act S (E (E x)) b) (placeShifts act U (E (E x)) b)
        τ δ (separationError τ δ η) := by
  have h := disjoint_products B htau htau1 hd hd1 he ex
    (placeShifts_factor act S U add disj ht tx hb bx hn cap hz)
  have lim := separation_depth (ht.trans tx) hn
  apply h.mono
  · intro g hg
    obtain ⟨a,ha,p,rfl⟩ := (placeShifts_mem _ _).mp
      (splitPool_window act S zero add hb _ hg)
    exact (placeShifts_mem _ _).mpr ⟨a,opSet_mono _ (Nat.le_trans (Nat.le_succ _) lim) ha,p,rfl⟩
  · intro g hg
    obtain ⟨a,ha,p,rfl⟩ := (placeShifts_mem _ _).mp hg
    exact (placeShifts_mem _ _).mpr ⟨a,opSet_mono _ lim ha,p,rfl⟩

#print axioms splitPool_window
#print axioms placeShifts_factor
#print axioms separation_depth
#print axioms disjoint_ground
end ConcreteF.TriEnergy
