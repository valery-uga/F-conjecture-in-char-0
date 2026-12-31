import ObliqueFixed

/-!
# Four endpoint marks and two points at a common new pole

Precompose the reordered chart by multiplication by X/(X-c).
The endpoint multiples of X now have coefficient pairs (d,-dc).
The new partners have zero slope and different intercepts.
-/
open scoped Classical
open RationalSections.Compactness (Paint)
open ConcreteF.Final ConcreteF.TriEnergy ConcreteF.SecondChart
open ConcreteF.ObliqueQuartet (partner n n_line n_partner)
open ConcreteF.Pencil (Nine frame frameRow frame_colors)
open RatFunc (C X)
noncomputable section
namespace ConcreteF.Oblique
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ConcreteF.primeP ConcreteF.dimD

def axisPoint (c a : Ground) : Pt Ground := (a,-a*c)
def remote (c a : Ground) : Pt Ground := (0,a-c)
def vertex (c r d e : Ground) : Nine :=
  fun j => ![![remote c 1,remote c r,remote c 1],
    ![axisPoint c 0,axisPoint c d,axisPoint c 0],
    ![axisPoint c 1,axisPoint c e,axisPoint c 1]] j.1 j.2

def four (χ : RatFunc Ground → Fin 4) (d e : Ground) :=
  χ 0 = 3 ∧ χ X = 2 ∧ d ≠ 0 ∧ e ≠ 1 ∧ χ (C d*X) = 3 ∧ χ (C e*X) = 2

def six (χ : RatFunc Ground → Fin 4) (d e c r : Ground) :=
  four χ d e ∧ χ (partner 1 c) = 1 ∧ χ (partner r c) = 1

variable {T : Table Ground} {p : Paint} {m : Posn Ground} {i : T.Active}
    {c r d e : Ground} {u : ℕ}

theorem vertices (hc : C c ∈ opSet omegaK u) (hr : C r ∈ opSet omegaK u)
    (hd : C d ∈ opSet omegaK u) (he : C e ∈ opSet omegaK u) :
    ∀ j, Bdd omegaK (u+2) (vertex c r d e j) := by
  have z : C (0:Ground) ∈ opSet omegaK u := by rw [map_zero]; exact opSet_zero _ _
  have o : C (1:Ground) ∈ opSet omegaK u := by rw [map_one]; exact opSet_one _ _
  have along (x : Ground) (h : C x ∈ opSet omegaK u) : Bdd omegaK (u+2) (axisPoint c x) := by
    refine ⟨opSet_mono _ (by omega : u ≤ u+2) h,?_⟩
    change C (-x*c) ∈ _
    rw [map_mul,map_neg]
    exact opSet_mul (opSet_neg h) (opSet_mono _ (Nat.le_succ _) hc)
  have other (x : Ground) (h : C x ∈ opSet omegaK u) : Bdd omegaK (u+2) (remote c x) := by
    refine ⟨opSet_mono _ (by omega : u ≤ u+2) z,?_⟩
    change C (x-c) ∈ _
    rw [map_sub]
    exact opSet_mono _ (Nat.le_succ _) (opSet_sub h hc)
  rintro ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · exact other _ o
  · exact other _ hr
  · exact other _ o
  · exact along _ z
  · exact along _ hd
  · exact along _ z
  · exact along _ o
  · exact along _ he
  exact along _ o

theorem present (ne : r ≠ 1)
    (h : six (p.val ∘ T.colors i ∘ m) d e c r) :
    FixedPencil.formed (frame T (m*n c)) (0,-c) (vertex c r d e) (frameRow T (m*n c) i) := by
  let χ := (frame T (m*n c)).colors (frameRow T (m*n c) i)
  have read (a) : χ (sec a) = T.colors i (m (n c (sec a))) := frame_colors T (m*n c) i _
  obtain ⟨⟨z,o,dd,ee,b,f⟩,g,k⟩ := h
  have graph (a : Ground) : OnGraph (0,-c) (axisPoint c a) := by
    simp only [OnGraph,axisPoint]
    ring
  let R := vertex c r d e
  have h0 (a) : p.val (χ (sec (FixedPencil.points R 0 a))) = 1 := by
    fin_cases a
    · change p.val (χ (sec (0,1-c))) = 1
      rw [read,n_partner]; exact g
    change p.val (χ (sec (0,r-c))) = 1
    rw [read,n_partner]; exact k
  have h1 (a) : p.val (χ (sec (FixedPencil.points R 1 a))) = 3 := by
    fin_cases a
    · change p.val (χ (sec (0,-0*c))) = 3
      rw [read,n_line,map_zero,zero_mul]; exact z
    change p.val (χ (sec (d,-d*c))) = 3
    rw [read,n_line]; exact b
  have h2 (a) : p.val (χ (sec (FixedPencil.points R 2 a))) = 2 := by
    fin_cases a
    · change p.val (χ (sec (1,-1*c))) = 2
      rw [read,n_line,map_one,one_mul]; exact o
    change p.val (χ (sec (e,-e*c))) = 2
    rw [read,n_line]; exact f
  refine ⟨⟨?_,?_,?_,fun e => dd (congrArg Prod.fst e.symm),
    fun a => ee (congrArg Prod.fst a.symm)⟩,?_,?_⟩
  · intro a; fin_cases a; exact graph 0; exact graph d
  · intro a; fin_cases a; exact graph 1; exact graph e
  · intro a t eq
    have z := (h1 a).symm.trans ((congrArg (fun v => p.val (χ (sec v))) eq).trans (h2 t))
    exact (by decide : (3:Fin 4) ≠ 2) z
  · intro e
    have eq : r-c = 1-c := congrArg Prod.snd e.symm
    exact ne (sub_left_inj.mp eq)
  intro j
  have hit := Windows.Two.named p
  have names : ∀ a b c : Fin 4, ({a,b,c} : Finset (Fin 4)) = {1,2,3} →
      tricolor a c b := by decide +kernel
  change tricolor (χ (sec (FixedPencil.points R 0 j.1))) (χ (sec (FixedPencil.points R 1 j.2)))
    (χ (sec (FixedPencil.points R 2 j.2)))
  rw [p.val.eq_symm_apply.mpr (h0 j.1),p.val.eq_symm_apply.mpr (h1 j.2),
    p.val.eq_symm_apply.mpr (h2 j.2)]
  exact names _ _ _ hit

#print axioms present
end ConcreteF.Oblique
