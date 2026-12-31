import PolePath
import ChartOps

/-!
# Expression depth for all the probes in a ray path

The increments are at depth b+3, each translated pole offset at b+6.
Every quartet in the path uses labels at depth at most b+15.
-/
open scoped Classical
open ConcreteF.SecondChart
open RatFunc (C)
noncomputable section
namespace ConcreteF.ManyPole.Ray

variable {k : Type*} [Field k] {w c q s y y' z h t r : k} {b d n j : ℕ}

def low (w : k) (b : ℕ) (x : k) := C x ∈ opSet w b

theorem low.up (p : low w b h) (l : b ≤ d) : low w d h := opSet_mono _ l p

theorem low.add (p : low w b h) (v : low w b t) : low w (b+1) (h+t) := by
  rw [low,map_add]
  exact opSet_add p v

theorem low.sub (p : low w b h) (v : low w b t) : low w (b+1) (h-t) := by
  rw [low,map_sub]
  exact opSet_sub p v

theorem low.mul (p : low w b h) (v : low w b t) : low w (b+1) (h*t) := by
  rw [low,map_mul]
  exact opSet_mul p v

theorem low.div (p : low w b h) (v : low w b t) : low w (b+1) (h/t) := by
  rw [low,map_div₀]
  exact opSet_div p v

theorem low.one (w : k) (b : ℕ) : low w b 1 := by rw [low,map_one]; exact opSet_one _ _
theorem low.nat (w : k) (n : ℕ) : low w n n := by rw [low,map_natCast]; exact CRT.nat_depth w n

structure Data (w : k) (b : ℕ) (y y' z c q h : k) : Prop where
  first : low w b y
  second : low w b y'
  center : low w b z
  pole : low w b c
  slope : low w b q
  start : low w b h

theorem low.den (hq : low w b q) (hs : low w b s) : low w (b+2) (1-q*s) :=
  (low.one _ _).sub (hq.mul hs)

theorem low.offset (hq : low w b q) (hs : low w b s) : low w (b+3) (Ray.offset q s) :=
  (hs.up (by omega : b ≤ b+2)).div (hq.den hs)

theorem low.point (hz : low w b z) (hc : low w b c) (hq : low w b q)
    (hh : low w b h) : Ray.point z c q h ∈ opSet w (b+5) :=
  poleLabel_mem (hc.up (by omega : b ≤ b+2)) ((hz.up (by omega)).add (hh.mul hq))
    (hh.up (by omega))

theorem low.partner (hz : low w b z) (hc : low w b c) (hq : low w b q)
    (hs : low w b s) (hr : low w b r) (ok : 1-q*s ≠ 0) :
    Ray.partner z c q s r ∈ opSet w (b+7) := by
  have den := hq.den hs
  have a : low w (b+4) (c+Ray.offset q s) := (hc.up (by omega)).add (hq.offset hs)
  have t : low w (b+4) (z+r*q/(1-q*s)) :=
    (hz.up (by omega)).add (((hr.mul hq).up (by omega)).div den)
  have u : low w (b+4) (r/(1-q*s)^2) := by
    rw [sq]
    exact (hr.up (by omega)).div (den.mul den)
  rw [partner_expr _ _ _ ok]
  exact poleLabel_mem a t u

namespace Data
variable (a : Data w b y y' z c q h)
include a

theorem size (ht : low w b t) (hn : n ≤ b) :
    low w (b+3) (stride h t (y'-y) n) :=
  ((ht.sub a.start).up (by omega : b+1 ≤ b+2)).div
    (((low.nat w n).up (by omega)).mul (a.second.sub a.first))

theorem shift (ht : low w b t) (hn : n ≤ b) :
    low w (b+6) (offset q (stride h t (y'-y) n)) :=
  (a.slope.up (by omega : b ≤ b+3)).offset (a.size ht hn)

theorem along (hs : low w (b+3) s) (hj : j ≤ b) :
    low w (b+5) (amplitude h (y'-y) s j) :=
  (a.start.up (by omega : b ≤ b+4)).add
    (((((low.nat w j).up (by omega)).mul (a.second.sub a.first)).up (by omega)).mul hs)

theorem pt (hs : low w (b+3) s) (hj : j ≤ b) :
    point z c q (amplitude h (y'-y) s j) ∈ opSet w (b+15) :=
  opSet_mono _ (by omega : b+10 ≤ b+15) (low.point (a.center.up (by omega : b ≤ b+5))
    (a.pole.up (by omega)) (a.slope.up (by omega)) (a.along hs hj))

theorem aux (hs : low w (b+3) s) (hj : j ≤ b) (ok : 1-q*s ≠ 0) :
    partner z c q s (factor y z (amplitude h (y'-y) s j) s) ∈ opSet w (b+15) := by
  have r : low w (b+6) (factor y z (amplitude h (y'-y) s j) s) :=
    (a.along hs hj).sub ((((a.first.sub a.center).up (by omega)).mul hs).up (by omega))
  exact opSet_mono _ (by omega : b+13 ≤ b+15) (low.partner (a.center.up (by omega : b ≤ b+6))
    (a.pole.up (by omega)) (a.slope.up (by omega)) (hs.up (by omega)) r ok)

end Data
#print axioms Data.aux
end ConcreteF.ManyPole.Ray
