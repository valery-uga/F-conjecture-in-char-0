import FlatLast

/-!
# Three quartets at an oblique pole

In the chart with endpoints 0 and X, the points of the opposite color
are the constants a and b and the return (1-s)X + sa. The three
quartets share the same partner. Their constant ratios force its color.
-/

open scoped Classical
open RatFunc (C X)
open ConcreteF.ManyPole.Ray (low)
noncomputable section
namespace ConcreteF.ObliqueQuartet

variable {k : Type*} [Field k] {S : Finset (RatFunc k)} {χ : RatFunc k → Fin 4}
    {a b s l c w : k} {d : ℕ}

def partner (a c : k) : RatFunc k := C (a-c)*X/(X-C c)

def first (a b : k) (l : k) := 1+(b-a)*l
def second (a s : k) (l : k) := (s-1)*(a*l-1)

/-- All entries used in the three applications of the quartet rule. -/
structure Listed (S : Finset (RatFunc k)) (a b s l : k) : Prop where
  zero : 0 ∈ S
  variablePt : X ∈ S
  start : C a ∈ S
  other : C b ∈ S
  returned : C (1-s)*X + C (s*a) ∈ S
  test₁ : C (first a b l)*X ∈ S
  test₂ : C (second a s l)*X ∈ S
  extra : partner a l⁻¹ ∈ S

theorem ratio_start (ha : a ≠ 0) (c : k) :
    (partner a c-0)*(C a-X) = C ((a-c)/a)*(partner a c-X)*(C a-0) := by
  have na : C a ≠ 0 := (map_ne_zero _).mpr ha
  have den := PolePair.X_nonzero c
  simp only [partner,map_div₀,map_sub,sub_zero]
  field_simp
  ring

private theorem denominator (hl : l ≠ 0) : C l * X - 1 ≠ 0 := by
  have nl : C l ≠ 0 := (map_ne_zero _).mpr hl
  have eq : C l * (X - C l⁻¹) = C l * X - 1 := by
    rw [mul_sub,map_inv₀,mul_inv_cancel₀ nl]
  exact eq ▸ mul_ne_zero nl (PolePair.X_nonzero l⁻¹)

theorem partner_eq (a : k) (hl : l ≠ 0) :
    partner a l⁻¹ = (C a*C l-1)*X/(C l*X-1) := by
  have nl : C l ≠ 0 := (map_ne_zero _).mpr hl
  rw [partner,div_eq_div_iff (PolePair.X_nonzero _) (denominator hl)]
  simp only [map_sub,map_inv₀]
  field_simp

theorem ratio_first (hl : l ≠ 0) (hf : first a b l ≠ 0) :
    (partner a l⁻¹-0)*(C (first a b l)*X-C b) =
      C ((1-a*l)/first a b l)*(partner a l⁻¹-C b)*(C (first a b l)*X-0) := by
  have den := denominator hl
  have nf : C (first a b l) ≠ 0 := (map_ne_zero _).mpr hf
  rw [partner_eq a hl,map_div₀]
  field_simp
  simp only [first,map_add,map_one,map_mul,map_sub]
  ring

theorem ratio_second (hl : l ≠ 0) (hg : second a s l ≠ 1) :
    (partner a l⁻¹-X)*(C (second a s l)*X-(C (1-s)*X+C (s*a))) =
      C (a*l/(1-second a s l))*(partner a l⁻¹-(C (1-s)*X+C (s*a)))*
        (C (second a s l)*X-X) := by
  have den := denominator hl
  have ng : C (1-second a s l) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hg.symm)
  rw [partner_eq a hl,map_div₀]
  field_simp
  simp only [second,map_sub,map_one,map_mul]
  ring

theorem force (rule : QuartetsOn S χ) (labels : Listed S a b s l)
    (ha : a ≠ 0) (hl : l ≠ 0) (hf : first a b l ≠ 0) (hg : second a s l ≠ 1)
    (h0 : χ 0 = 3) (hX : χ X = 2) (haB : χ (C a) = 1) (hbB : χ (C b) = 1)
    (hsB : χ (C (1-s)*X+C (s*a)) = 1)
    (hfA : χ (C (first a b l)*X) = 0) (hgA : χ (C (second a s l)*X) = 0) :
    χ (partner a l⁻¹) = 1 := by
  have start := rule _ labels.zero _ labels.variablePt _ labels.start _ labels.extra _
    (ratio_start ha l⁻¹)
  have one := rule _ labels.zero _ labels.other _ labels.test₁ _ labels.extra _
    (ratio_first hl hf)
  have two := rule _ labels.variablePt _ labels.returned _ labels.test₂ _ labels.extra _
    (ratio_second hl hg)
  simp only [h0,hX,haB,hbB,hsB,hfA,hgA] at start one two
  omega

theorem first_low (ha : low w d a) (hb : low w d b) (hl : low w d l) :
    low w (d+3) (first a b l) :=
  (low.one _ _).add ((hb.sub ha).mul (hl.up (by omega)))

theorem second_low (ha : low w d a) (hs : low w d s) (hl : low w d l) :
    low w (d+3) (second a s l) :=
  ((hs.sub (low.one _ _)).up (by omega : d+1 ≤ d+2)).mul ((ha.mul hl).sub (low.one _ _))

theorem partner_mem (ha : low w d a) (hc : low w d c) :
    partner a c ∈ opSet w (d+3) :=
  opSet_div (opSet_mul (ha.sub hc) (opSet_X _ _))
    (opSet_mono _ (by omega : d+1 ≤ d+2) (opSet_sub (opSet_X _ _) hc))

theorem listed_ops (ha : low w d a) (hb : low w d b) (hs : low w d s) (hl : low w d l) :
    Listed (opSet w (d+4)) a b s l := by
  have hc : low w (d+1) l⁻¹ := by
    rw [low,map_inv₀]
    exact opSet_inv hl
  have ret : C (1-s)*X+C (s*a) ∈ opSet w (d+3) :=
    opSet_add (opSet_mul ((low.one _ _).sub hs) (opSet_X _ _))
      ((hs.mul ha).up (by omega))
  exact ⟨opSet_zero _ _,opSet_X _ _,ha.up (by omega),hb.up (by omega),
    opSet_mono _ (by omega) ret,opSet_mul (first_low ha hb hl) (opSet_X _ _),
    opSet_mul (second_low ha hs hl) (opSet_X _ _),partner_mem (ha.up (by omega)) hc⟩

#print axioms force
#print axioms listed_ops
end ConcreteF.ObliqueQuartet
