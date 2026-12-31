import Growth

/-!
A cost semantics for the finite menu schedule.

A job is given a price for the answer to each request and returns the
total record bound. The price includes the incoming records. A body may
ask for the whole remainder of a list many times while determining its
next choices. The cost of each such call is part of the body's bound as
a function of the price, not an a priori count of leaves.
-/

namespace ExplicitCurve

abbrev Fn := Nat → Nat
abbrev Job := Fn → Fn

def Pays (f : Job) (r : Nat) : Prop :=
  ∀ (T : Size) (V : Fn), (∀ x, V x ≤ T x) → ∀ x, f V x ≤ H r T x

def maximum (f g : Job) : Job := fun V x => max (f V x) (g V x)

theorem raiseLevel {o : Job} {r s : Nat} (ho : Pays o r) (h : r ≤ s) :
    Pays o s := by
  intro T V hv x
  exact Nat.le_trans (ho T V hv x) (levels_mono h T x)

theorem maximumPays {f g : Job} {r s : Nat} (h : Pays f r) (k : Pays g s) :
    Pays (maximum f g) (max r s) := by
  intro T V hv x
  exact Nat.max_le.mpr ⟨raiseLevel h (Nat.le_max_left r s) T V hv x,
                          raiseLevel k (Nat.le_max_right r s) T V hv x⟩

/-- One more instruction may use the tail from inside its body, or after
returning, or in both ways. An instruction or the tail can be omitted. -/
def chain (p : Job) (V : Fn) : Nat → Fn
  | 0 => V
  | n+1 => fun x =>
      let tail := chain p V n
      let a := p tail x
      max (tail x) (max a (tail a))

def scan (p : Job) : Job := fun V x => chain p V x x

theorem chainAux {p : Job} {r : Nat} (hp : Pays p r)
    (T : Size) (V : Fn) (hv : ∀ x, V x ≤ T x) (n : Nat) :
    ∀ x, chain p V n x ≤ repeatFn (H (r+1)).run n T x := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro x
    let U := repeatFn (H (r+1)).run n T
    have h : p (chain p V n) x ≤ H r U x := hp U _ ih x
    have h₁ : chain p V n x ≤ H (r+1) U x :=
      Nat.le_trans (ih x) (pays_call (H (r+1)) U x)
    have h₂ : p (chain p V n) x ≤ H (r+1) U x :=
      Nat.le_trans h (one_step (H r) U x)
    have h₃ : chain p V n (p (chain p V n) x) ≤ H (r+1) U x :=
      Nat.le_trans (ih _) (Nat.le_trans (U.mono h) (append_bound r U x))
    exact Nat.max_le.mpr ⟨h₁, Nat.max_le.mpr ⟨h₂,h₃⟩⟩

theorem scanPays {p : Job} {r : Nat} (hp : Pays p r) : Pays (scan p) (r+2) := by
  intro T V hv x
  have h₀ := Nat.le_trans (Nat.le_succ x) (count_ge x)
  exact Nat.le_trans (chainAux hp T V hv x x)
    (repeat_level (H (r+1)) (srefl T) h₀ x)

theorem scanThrough {p : Job} {r : Nat} (hp : Pays p r)
    (T : Size) (V : Fn) (hv : ∀ x, V x ≤ T x) {m x : Nat} (h : m ≤ x) :
    chain p V m x ≤ H (r+2) T x := by
  have h₀ := Nat.le_trans (Nat.le_trans h (Nat.le_succ x)) (count_ge x)
  exact Nat.le_trans (chainAux hp T V hv m x)
    (repeat_level (H (r+1)) (srefl T) h₀ x)

/-- A node of height n+1 may call either the external continuation or
another node with a smaller counter. Siblings may depend on earlier
returns, with no predetermined bound on their widths. -/
def node (p : Job) (V : Fn) : Nat → Fn
  | 0 => fun x => max (V x) (p V x)
  | n+1 => fun x => max (node p V n x) (p (node p V n) x)

def descent (p : Job) : Job := fun V x => node p V x x

theorem nodeAux {p : Job} {r : Nat} (hp : Pays p r)
    (T : Size) (V : Fn) (hv : ∀ x, V x ≤ T x) (n : Nat) :
    ∀ x, node p V n x ≤ repeatFn (H r).run (n+1) T x := by
  induction n with
  | zero =>
    intro x
    exact Nat.max_le.mpr ⟨Nat.le_trans (hv x) (pays_call (H r) T x), hp T _ hv x⟩
  | succ n ih =>
    intro x
    let U := repeatFn (H r).run (n+1) T
    exact Nat.max_le.mpr ⟨Nat.le_trans (ih x) (pays_call (H r) U x), hp U _ ih x⟩

theorem nodesThrough {p : Job} {r : Nat} (hp : Pays p r)
    (T : Size) (V : Fn) (hv : ∀ x, V x ≤ T x) {m x : Nat} (h : m ≤ x) :
    node p V m x ≤ H (r+1) T x := by
  have h₀ := Nat.le_trans (Nat.succ_le_succ h) (count_ge x)
  exact Nat.le_trans (nodeAux hp T V hv m x) (repeat_level (H r) (srefl T) h₀ x)

theorem descentPays {p : Job} {r : Nat} (hp : Pays p r) :
    Pays (descent p) (r+2) := by
  intro T V hv x
  exact Nat.le_trans (nodesThrough hp T V hv (Nat.le_refl x)) (one_step (H (r+1)) T x)

/-- A direct block can use one continuation call between two elementary
size updates at each step. The cap is a function of the input. -/
def packet : Job := fun V x =>
  repeatFn (fun y => E (V (E y))) (count x) x

theorem packetAux (T : Size) (V : Fn) (hv : ∀ x, V x ≤ T x) (n x : Nat) :
    repeatFn (fun y => E (V (E y))) n x ≤ repeatFn (sandwich T).eval n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact E.mono (Nat.le_trans (hv _) (T.mono (E.mono ih)))

theorem packetPays : Pays packet 0 := by
  intro T V hv x
  exact packetAux T V hv (count x) x

def directBlock : Job := scan (scan (scan (scan packet)))

theorem directBlockPays : Pays directBlock 8 :=
  scanPays (scanPays (scanPays (scanPays packetPays)))

structure Plan where
  level : Nat
  cost : Job
  verified : Pays cost level

def Plan.either (P Q : Plan) : Plan :=
  ⟨max P.level Q.level, maximum P.cost Q.cost, maximumPays P.verified Q.verified⟩

def Plan.loop (P : Plan) : Plan :=
  ⟨P.level+2, scan P.cost, scanPays P.verified⟩

def Plan.counter (P : Plan) : Plan :=
  ⟨P.level+2, descent P.cost, descentPays P.verified⟩

def Plan.series (ps : List Plan) (direct : Plan) : Plan :=
  ((ps.foldr Plan.either direct).loop).loop

theorem Plan.below (P : Plan) {n : Nat} (h : P.level ≤ n) (x : Nat) :
    P.cost id x ≤ H n identity x :=
  raiseLevel P.verified h identity id (fun _ => Nat.le_refl _) x

theorem Plan.finalBound (P : Plan) (h : P.level ≤ 10^6) :
    P.cost id x0 ≤ H (10^6) identity x0 := P.below h x0

/-- Abstract direct block. A separately checked record calculation
has to supply the premise when instantiating the schedule. -/
def direct (p : Job) (hp : Pays p 8) : Plan := ⟨8,p,hp⟩

def request : Job := fun V => V
def ask : Plan := ⟨8, request, by
  intro T V hv x
  exact Nat.le_trans (hv x) (pays_call (H 8) T x)⟩

#print axioms chainAux
#print axioms nodesThrough
#print axioms Plan.below

end ExplicitCurve
