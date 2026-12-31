import SpectralLift
import SpectralProduct
import SignedCutSkip

/-!
# Producing the cut requests over the actual cyclotomic field

The target accuracy at the places is 1/n. A member of a requested cut
is tested only when its relative displacement is at most 1/(4n) there.
A single weak-approximation construction handles every choice of these
requests, including disjoint products. No unknown color data enter it.
-/
open scoped Classical BigOperators NumberField
open ConcreteF.Final ConcreteF.CRT ConcreteF.TriEnergy.Signed
open RationalSections.Localization (PrimeOf AllPlaces placeNorm)
open ExplicitCurve
noncomputable section
namespace ConcreteF.TriEnergy.Spectral

local instance (priority := 2000) liftDecEq : DecidableEq Groundˣ :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := 2005) subDecEq {V : Places} : DecidableEq ↥V :=
  fun a b => Classical.propDecidable (a = b)

variable {d x n h e : ℕ} {S : Places} {J : Type*} [Fintype J]
    {φ : ↥S → Groundˣ → Groundˣ} {Y : Cut ↥S → Finset Groundˣ}

def liftAccuracy (S : Places) (n : ℕ) := 8 * S.card^2 * n

structure Eligible (S : Places) (d n : ℕ) (Y : Cut ↥S → Finset Groundˣ) : Prop where
  small : ∀ C, ∀ a ∈ Y C, RatFunc.C a.val ∈ opSet omegaK d
  near : ∀ C, ∀ a ∈ Y C, ∀ j : ↥S, C j = true →
    placeNorm j.val (a.val-1) ≤ (4*(n:ℝ))⁻¹

theorem eligible_mulWin (U S : Places) (d n : ℕ) {t : ℝ}
    (ht : t ≤ (4*(n:ℝ))⁻¹) :
    Eligible S d n (fun C => mulWin U (restrictPlaces C) t d) := by
  refine ⟨fun _ _ h => (mem_mulWin.mp h).1,fun C _ h j e => ?_⟩
  exact ((mem_mulWin.mp h).2.1 _ ((restrictPlaces_mem C j.val).mpr
    ⟨j.property,e⟩)).trans ht

theorem eligible_allMul (S : Places) (d n : ℕ) {t : ℝ}
    (ht : t ≤ (4*(n:ℝ))⁻¹) :
    Eligible S d n (fun C => allMul (restrictPlaces C) t d) := by
  have m (C : Cut ↥S) (a : Groundˣ) (ha : a ∈ allMul (restrictPlaces C) t d) :
      RatFunc.C a.val ∈ opSet omegaK d ∧ window (restrictPlaces C) t (a.val-1) := by
    simpa only [allMul,multipliers,scalars,Finset.mem_preimage,Finset.mem_filter] using ha
  refine ⟨fun C a ha => (m C a ha).1,fun C a ha j e => ?_⟩
  exact ((m C a ha).2 _ ((restrictPlaces_mem C j.val).mpr ⟨j.property,e⟩)).trans ht

theorem Eligible.insert_small (hY : Eligible S d n Y) {C : Cut ↥S}
    {a : Groundˣ} (ha : a ∈ insert 1 (Y C)) : RatFunc.C a.val ∈ opSet omegaK d := by
  rcases Finset.mem_insert.mp ha with h|h
  · rw [h,Units.val_one,map_one]; exact opSet_one _ _
  exact hY.small C a h

theorem Eligible.insert_near (hY : Eligible S d n Y) {C : Cut ↥S}
    {a : Groundˣ} (ha : a ∈ insert 1 (Y C)) (j : ↥S) (hj : C j = true) :
    placeNorm j.val (a.val-1) ≤ (4*(n:ℝ))⁻¹ := by
  rcases Finset.mem_insert.mp ha with h|h
  · rw [h,Units.val_one,sub_self,map_zero]; positivity
  exact hY.near C a h j hj

theorem generator_small (hY : Eligible S d n Y) (hl : Lifts S d h e φ)
    (v : ↥S) (a : Groundˣ) (ha : a ∈ liftNeeded Y φ v) :
    RatFunc.C a.val ∈ opSet omegaK e := by
  obtain ⟨C,_,p⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp p
  exact hl.small v r (hY.insert_small hr)

private theorem tolerance {m l n : ℕ} (hm : 0 < m) (hb : l ≤ m) (hn : 0 < n) :
    let r := (((8*m^2*n:ℕ):ℝ))⁻¹
    2*(m:ℝ)*r ≤ 1 ∧
    2*(l:ℝ)*(2*(m:ℝ)*r) ≤ 1 ∧
    2*(4*(n:ℝ))⁻¹ + 2*(l:ℝ)*(2*(m:ℝ)*r) ≤ (n:ℝ)⁻¹ := by
  have m1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have n1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have pm : 0 < (m:ℝ) := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have b : (l:ℝ) ≤ m := by exact_mod_cast hb
  dsimp only
  push_cast
  have u : 2*(l:ℝ)*(2*(m:ℝ)*(8*(m:ℝ)^2*n)⁻¹) ≤ 1/(2*(n:ℝ)) := by
    field_simp
    linarith only [b]
  refine ⟨?_,u.trans ?_,(add_le_add le_rfl u).trans ?_⟩
  · field_simp
    nlinarith
  · field_simp
    linarith
  · field_simp
    all_goals linarith

theorem product_near (hY : Eligible S d n Y) (hl : Lifts S d (liftAccuracy S n) e φ)
    (hs : 0 < S.card) (hn : 0 < n)
    (C : J → Cut ↥S) (hd : ∀ i j v, C i v = true → C j v = true → i = j)
    (sz : Fintype.card J ≤ S.card)
    (a : Groundˣ) (ha : a ∈ products Y φ C) :
    window S (n:ℝ)⁻¹ (a.val-1) := by
  obtain ⟨u,_,b⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp b
  intro v hv
  let p : ↥S := ⟨v,hv⟩
  let u' (j : J) := (u j).val
  let f j (i : ↥S) := φ i (u' j)
  have t (j : J) (i : ↥S) :
      placeNorm v (((if i = p then u' j else 1 : Groundˣ) : Ground) / (f j i).val - 1) ≤
        (liftAccuracy S n : ℝ)⁻¹ := by
    have h := hl.back i (u' j) (hY.insert_small (u j).property) v hv
    have e : ((if i = p then u' j else 1 : Groundˣ) : Ground) = target i (u' j) v := by
      by_cases g : i.val = v
      · rw [if_pos (show i = p from Subtype.ext g),target,if_pos g]
      rw [if_neg (show i ≠ p from fun h => g (congrArg Subtype.val h)),target,if_neg g]
      rfl
    rw [e]; exact h
  obtain ⟨small,wide,err⟩ := tolerance hs sz hn
  have eq : Fintype.card ↥S = S.card := Fintype.card_coe _
  have a0 : 0 ≤ ((liftAccuracy S n):ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have bnd := aux_product_close (placeNorm v) C p u' H f a0
    (show 0 ≤ (4*(n:ℝ))⁻¹ by positivity)
    (by simpa only [eq,liftAccuracy] using small)
    (by simpa only [eq,liftAccuracy] using wide)
    hd (fun j h => hY.insert_near (u j).property p h) t
  rw [eq] at bnd
  exact bnd.trans err

theorem product_small (hY : Eligible S d n Y) (hl : Lifts S d h e φ) (de : d ≤ e)
    (C : J → Cut ↥S) (sz : Fintype.card J ≤ S.card)
    (a : Groundˣ) (ha : a ∈ products Y φ C) :
    RatFunc.C a.val ∈ opSet omegaK (e+S.card+1+S.card) := by
  obtain ⟨u,_,b⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨H,_,rfl⟩ := Finset.mem_image.mp b
  apply opSet_mono _ (Nat.add_le_add_left sz _)
  apply mask_depth
  intro i
  rw [← Fintype.card_coe]
  exact auxiliary_depth _ (hY.insert_small (u i).property)
    (fun j => hl.small _ _ (hY.insert_small (u i).property)) de

theorem requested_in_window (hY : Eligible S d n Y)
    (hl : Lifts S d (liftAccuracy S n) e φ) (de : d ≤ e)
    (hs : 0 < S.card) (hn : 0 < n)
    (a : Groundˣ) (ha : a ∈ requested Y φ) :
    RatFunc.C a.val ∈ opSet omegaK (e+S.card+1+S.card) ∧ window S (n:ℝ)⁻¹ (a.val-1) := by
  rcases Finset.mem_union.mp ha with h|h
  · have dis : ∀ i j v : ↥S, alone i v = true → alone j v = true → i = j :=
      fun i j v hi hj => (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)
    exact ⟨product_small hY hl de alone (by simp) _ h,
      product_near hY hl hs hn alone dis (by simp) _ h⟩
  obtain ⟨C,_,h⟩ := Finset.mem_biUnion.mp h
  have sub : Fintype.card Unit ≤ S.card := by rw [Fintype.card_unit]; exact hs
  exact ⟨product_small hY hl de _ sub _ h,
    product_near hY hl hs hn _ (fun i j _ _ _ => Subsingleton.elim i j) sub _ h⟩

/-- Strengthening the initial lift precision also serves a weaker request,
including a request made for the subsequent signed-place calculation. -/
theorem Lifts.weaken (L : Lifts S d h e φ) (hn : 0 < n) (lh : n ≤ h) :
    Lifts S d n e φ := by
  have e' : (h:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr lh)
  exact ⟨L.small,fun j a k v hv => (L.fwd j a k v hv).trans e',
    fun j a k v hv => (L.back j a k v hv).trans e'⟩

theorem lift_pay (hd : primeP ≤ d) (dx : d+1 ≤ x) (sx : S.card ≤ x) (nx : n ≤ x) :
    liftAccuracy S n ≤ E x := by
  have big : 100 ≤ x := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (hd.trans ((Nat.le_succ _).trans dx)))
  have base : 2 ≤ x := by omega
  have two := Within.start base base
  have eight := Within.start base (show 8 ≤ x by omega)
  exact ((eight.mul ((Within.start base sx).pow two)).mul (Within.start base nx)).pay
    (by omega)

def liftAt (x : ℕ) := E (E (E x))

theorem liftAt_ge (x : ℕ) : x ≤ liftAt x :=
  (E.grows x).trans ((E.grows _).trans (E.grows _))

theorem products_pay (hd : primeP ≤ d) (dx : d+1 ≤ x) (sx : S.card ≤ x) :
    liftAt x + S.card + 1 + S.card ≤ E (liftAt x) := by
  have big : 100 ≤ x := (show 100 ≤ 2^816 by decide +kernel).trans
    (primeP_large.le.trans (hd.trans ((Nat.le_succ _).trans dx)))
  have b := liftAt_ge x
  have base : 2 ≤ liftAt x := by omega
  have v := Within.start base (sx.trans b)
  have t := Within.start base (Nat.le_refl (liftAt x))
  have one := Within.start base (Nat.one_le_of_lt base)
  exact (((t.add v).add one).add v).pay (by omega)

/-- The field lifts for the amplitude estimates and all masked products
are generated simultaneously. This is before any averaging coefficients or
a successful node of the tree are selected. -/
theorem finite_lifts (hd : primeP ≤ d) (dx : d+1 ≤ x)
    (hs : 0 < S.card) (sx : S.card ≤ x)
    (hn : 0 < n) (nx : n ≤ x) (hu : 0 < h) (ux : h ≤ E x)
    (cap : ∀ v : PrimeOf Ground, Sum.inr v ∈ S → Ideal.absNorm v.asIdeal ≤ ExplicitCurve.P x)
    (hY : Eligible S d n Y) :
    ∃ φ, Lifts S d h (liftAt x) φ ∧
      (∀ v, ∀ a ∈ liftNeeded Y φ v, RatFunc.C a.val ∈ opSet omegaK (liftAt x)) ∧
      ∀ a ∈ requested Y φ,
        RatFunc.C a.val ∈ opSet omegaK (E (liftAt x)) ∧ window S (n:ℝ)⁻¹ (a.val-1) := by
  have pos : 0 < liftAccuracy S n := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos hs)) hn
  have ub := lift_pay hd dx sx nx
  have p : 0 < max h (liftAccuracy S n) := hu.trans_le (le_max_left _ _)
  obtain ⟨φ,L⟩ := make_lifts hd (dx.trans (E.grows _)) p (max_le ux ub)
    (fun v hv => (cap v hv).trans (ExplicitCurve.P.mono (E.grows _)))
  refine ⟨φ,L.weaken hu (le_max_left _ _),generator_small hY L,fun a ha => ?_⟩
  have le := ((Nat.le_succ _).trans dx).trans (liftAt_ge _)
  obtain ⟨p1,p2⟩ := requested_in_window hY (L.weaken pos (le_max_right _ _)) le hs hn a ha
  exact ⟨opSet_mono _ (products_pay hd dx sx) p1,p2⟩

#print axioms finite_lifts

#print axioms generator_small
#print axioms requested_in_window
end ConcreteF.TriEnergy.Spectral
