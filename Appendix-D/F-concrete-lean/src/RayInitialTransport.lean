import RayInitialDefs

/-!
# Product mass before retaining rich directions

A fixed scalar h moves the original core by the inverse chart followed
by multiplication of all sections by h. The movement is an actual
injection of finite rows. Averaging the independent scalar retains the
full initial mass. This is the initial lower bound in Note D §6.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final
open ConcreteF.Motions (scale small small_scale scale_apply)
open ConcreteF.MoveVertex (ray injection_bound)
open ConcreteF.Windows.Two (anchored noReturn canonicalEvent inChart)
open ConcreteF.RayLaw (Law)
noncomputable section
namespace ConcreteF.RayInitial

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {b n u t d : ℕ} {g : Posn Ground}
    {I A : Finset Ground} {a a' c c' : Ground}

def step (g : Posn Ground) (h : Ground) (hn : h ≠ 0) : Posn Ground :=
  scale (Units.mk0 (RatFunc.C h) ((map_ne_zero _).mpr hn)) * g⁻¹

theorem step_small (hg : small omegaK u g) {h : Ground} (hn : h ≠ 0)
    (hh : RatFunc.C h ∈ opSet omegaK t) : small omegaK (t+2*u+12) (step g h hn) :=
  ((small_scale (u:=Units.mk0 (RatFunc.C h) ((map_ne_zero _).mpr hn)) hh).mul hg.inv).mono
    (by omega)

theorem step_forward (g : Posn Ground) (h : Ground) (hn : h ≠ 0)
    (x : RatFunc Ground) : step g h hn (g x) = RatFunc.C h * x := by
  simp [step]

theorem step_inv (g : Posn Ground) (h : Ground) (hn : h ≠ 0) (i a : Ground) :
    (step g h hn)⁻¹ (ray i (h*a)) = g (ray i a) := by
  apply (step g h hn).injective
  rw [step_forward]
  have he : (step g h hn) ((step g h hn)⁻¹ (ray i (h*a))) = ray i (h*a) :=
    (step g h hn).apply_symm_apply _
  rw [he]
  simp only [ray,map_mul,mul_assoc]

theorem step_zero (g : Posn Ground) (h : Ground) (hn : h ≠ 0) :
    (step g h hn)⁻¹ 0 = g 0 := by
  apply (step g h hn).injective
  rw [step_forward, mul_zero]
  exact (step g h hn).apply_symm_apply 0

structure Included (I A : Finset Ground) (H : Law Ground) (n : ℕ) : Prop where
  dirs : ∀ i ∈ I, RatFunc.C i ∈ opSet omegaK n
  nonzero : ∀ a ∈ A, a ≠ 0
  tested : ∀ a ∈ A, ∀ h ∈ H.support, RatFunc.C (a/h) ∈ opSet omegaK n

theorem included_of_depth {H : Law Ground}
    (i : ∀ x ∈ I, RatFunc.C x ∈ opSet omegaK t)
    (nz : ∀ a ∈ A, a ≠ 0) (a : ∀ x ∈ A, RatFunc.C x ∈ opSet omegaK t)
    (dep : ∀ h ∈ H.support, RatFunc.C h ∈ opSet omegaK t)
    (room : t+1 ≤ n) : Included I A H n := by
  refine ⟨fun x hx => opSet_mono _ (by omega) (i x hx),nz,?_⟩
  intro y hy h hh
  rw [map_div₀]
  exact opSet_mono _ room (opSet_div (a y hy) (dep h hh))

variable (T : Table Ground) (H : Law Ground) (p : Paint)

theorem load_at (inc : Included I A H n) (h : ↥H.support)
    (hs : small omegaK b (step g h.val (H.nz _ h.property)))
    (s : T.Active)
    (orig : canonicalEvent n a a' c c' (inChart T g p s)) :
    Loaded T b H p I A a a' c c' (T.inject hs s,h) := by
  have hn := H.nz h.val h.property
  let z := (T.inject hs s,h)
  have rd (i x : Ground) :
      read T b H p z (ray i (h.val*x)) = inChart T g p s (ray i x) := by
    change p.val (T.χ _ (T.inject hs s) _) = _
    rw [T.inject_color,step_inv]
    rfl
  have r0 : read T b H p z 0 = inChart T g p s 0 := by
    change p.val (T.χ _ (T.inject hs s) _) = _
    rw [T.inject_color,step_zero]
    rfl
  change loaded _ _ _ _ _ _ h.val (read T b H p z)
  refine ⟨⟨r0.trans orig.1.1,(rd 0 a).trans orig.1.2.1,(rd 0 a').trans orig.1.2.2.1,
    (rd 1 c).trans orig.1.2.2.2.1,(rd 1 c').trans orig.1.2.2.2.2⟩,?_⟩
  intro i hi x hx
  have e := rd i (x/h.val)
  rw [mul_div_cancel₀ _ hn] at e
  rw [e]
  exact orig.2 i _ (inc.dirs _ hi) (inc.tested x hx _ h.property)
    (div_ne_zero (inc.nonzero x hx) hn)

theorem load_one (inc : Included I A H n) (h : ↥H.support)
    (hs : small omegaK b (step g h.val (H.nz _ h.property))) :
    mass T.wt (fun s => canonicalEvent n a a' c c' (inChart T g p s)) ≤
    mass (T.W (T.expand omegaK b)) (fun j => Loaded T b H p I A a a' c c' (j,h)) := by
  have le := injection_bound T.wt _ (T.W_nn (T.expand omegaK b))
    (fun _ : Fin 1 => T.inject hs) (fun _ => T.inject_wt hs)
    (fun s => canonicalEvent n a a' c c' (inChart T g p s))
    (fun j => Loaded T b H p I A a a' c c' (j,h))
    (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ s e => load_at T H p inc h hs s e)
  simpa only [Nat.cast_one,one_mul] using le

theorem joint_split {J : Type*} [Fintype J] (μ : J → ℝ)
    (L : Law Ground) (P : J × ↥L.support → Prop) :
    mass (RayCount.joint μ L.p) P =
    wgt L.p (fun h => mass μ (fun j => P (j,h))) := by
  rw [mass,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp only [RayCount.joint,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem load (inc : Included I A H n) (hg : small omegaK u g)
    (dep : ∀ h ∈ H.support, RatFunc.C h ∈ opSet omegaK t)
    (room : t+2*u+12 ≤ b) :
    mass T.wt (fun s => canonicalEvent n a a' c c' (inChart T g p s)) ≤
    mass (weight T b H) (Loaded T b H p I A a a' c c') := by
  rw [joint_split]
  apply le_trans (H.law.const _).symm.le
  exact wgt_mono H.law.nn (fun h => load_one T H p inc h
    ((step_small hg _ (dep h.val h.property)).mono room))

theorem product_lower (inc : Included I A H n) (hg : small omegaK u g)
    (dep : ∀ h ∈ H.support, RatFunc.C h ∈ opSet omegaK t)
    (room : t+2*u+12 ≤ b) {q : ℝ}
    (start : q ≤ mass T.wt (fun s => canonicalEvent n a a' c c' (inChart T g p s))) :
    q ≤ mass (weight T b H) (Loaded T b H p I A a a' c c') :=
  start.trans (load T H p inc hg dep room)

#print axioms load_at
#print axioms load_one
#print axioms product_lower
end ConcreteF.RayInitial
