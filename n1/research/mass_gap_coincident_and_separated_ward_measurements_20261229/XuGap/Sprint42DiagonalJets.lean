import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
The signed-permutation scalar channel of the order-two Taylor subtraction,
in physical coordinates. At a fixed cutoff, integrating by parts in the
finite site sum would spuriously identify independent jets.
-/
namespace XuGap.Sprint42.Diagonal

structure Jet (k : Type*) where
  value : k
  grad : Fin 4 → k
  lap : k

/-- The seven simultaneous signed-permutation scalar coefficients,
before any restriction to a constant trace profile or equal mass labels. -/
structure Coeff (k : Type*) where
  zeroOrder : k
  traceLap : k
  firstLap : k
  secondLap : k
  traceFirst : k
  traceSecond : k
  firstSecond : k

variable {k : Type*} [CommRing k]
def pairing (f h : Jet k) : k := ∑ i, f.grad i * h.grad i

def eval (c : Coeff k) (g f h : Jet k) : k :=
  c.zeroOrder * g.value * f.value * h.value +
  c.traceLap * g.lap * f.value * h.value +
  c.firstLap * g.value * f.lap * h.value +
  c.secondLap * g.value * f.value * h.lap +
  c.traceFirst * pairing g f * h.value +
  c.traceSecond * pairing g h * f.value +
  c.firstSecond * g.value * pairing f h

def flat : Jet k := ⟨1, fun _ => 0, 0⟩
def slope : Jet k := ⟨0, fun i => if i = 0 then 1 else 0, 0⟩
def curve : Jet k := ⟨0, fun _ => 0, 1⟩
def blank : Jet k := ⟨0, fun _ => 0, 0⟩

/-- Germs 1, x₁, x₁²/2 at one site, flatly zero at every other site. -/
def readSeven (observe : Jet k → Jet k → Jet k → k) : Coeff k :=
  ⟨observe flat flat flat, observe curve flat flat, observe flat curve flat,
   observe flat flat curve, observe slope slope flat, observe slope flat slope,
   observe flat slope slope⟩

theorem seven_exact (c : Coeff k) : readSeven (eval c) = c := by
  simp [readSeven, eval, pairing, flat, slope, curve]

variable {ι : Type*} [Fintype ι]

def ledger (c : ι → Coeff k) (g f h : ι → Jet k) : k :=
  ∑ i, eval (c i) (g i) (f i) (h i)

variable [DecidableEq ι]
def germ (i : ι) (u : Jet k) (j : ι) : Jet k := if j = i then u else blank

theorem at_site (c : ι → Coeff k) (i : ι) (g f h : Jet k) :
    ledger c (germ i g) (germ i f) (germ i h) = eval (c i) g f h := by
  unfold ledger
  rw [Finset.sum_eq_single i]
  · simp [germ]
  · intro j _ hji
    simp [germ, hji, eval, blank, pairing]
  · simp

theorem recover_all (c : ι → Coeff k) (i : ι) :
    readSeven (fun g f h => ledger c (germ i g) (germ i f) (germ i h)) = c i := by
  simp only [at_site, seven_exact]

/-- Coefficients still visible with constant trace profile. -/
def retained (c : Coeff k) : k × k × k × k :=
  (c.zeroOrder, c.firstLap, c.secondLap, c.firstSecond)

theorem constant_trace_at_site (c : ι → Coeff k) (i : ι) (f h : Jet k) :
    ledger c (fun _ => flat) (germ i f) (germ i h) = eval (c i) flat f h := by
  unfold ledger
  rw [Finset.sum_eq_single i]
  · simp [germ]
  · intro j _ hji
    simp [germ, hji, eval, pairing, blank]
  · simp

/-- Exact criterion to omit x K minus the derivative of the mass-pair
subtraction. The derivative ledger is extended with zero trace derivatives.
No information about these four equalities comes from separated supports. -/
theorem omission_iff (x : k) (K J : ι → Coeff k) :
    (∀ f h, x * ledger K (fun _ => flat) f h - ledger J (fun _ => flat) f h = 0) ↔
    ∀ i, retained (J i) =
      (x * (K i).zeroOrder, x * (K i).firstLap,
       x * (K i).secondLap, x * (K i).firstSecond) := by
  constructor
  · intro h i
    have hv (u v : Jet k) :
        eval (J i) flat u v = x * eval (K i) flat u v := by
      have hh := h (germ i u) (germ i v)
      rw [constant_trace_at_site, constant_trace_at_site, sub_eq_zero] at hh
      exact hh.symm
    unfold retained
    exact Prod.ext (by simpa [eval, pairing, flat] using hv flat flat)
      (Prod.ext (by simpa [eval, pairing, flat, curve] using hv curve flat)
        (Prod.ext (by simpa [eval, pairing, flat, curve] using hv flat curve)
          (by simpa [eval, pairing, flat, slope] using hv slope slope)))
  · intro h f g
    apply sub_eq_zero.mpr
    unfold ledger
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := h i
    simp only [retained, Prod.mk.injEq] at hi
    simp [eval, flat, pairing, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- At a point, separation makes every mass-pair scalar invisible. -/
theorem separated_zero (c : Coeff k) (g f h : Jet k) (d : f = blank ∨ h = blank) :
    eval c g f h = 0 := by
  rcases d with rfl | rfl <;> simp [eval, blank, pairing]

end XuGap.Sprint42.Diagonal

#print axioms XuGap.Sprint42.Diagonal.seven_exact
#print axioms XuGap.Sprint42.Diagonal.at_site
#print axioms XuGap.Sprint42.Diagonal.recover_all
#print axioms XuGap.Sprint42.Diagonal.constant_trace_at_site
#print axioms XuGap.Sprint42.Diagonal.omission_iff
#print axioms XuGap.Sprint42.Diagonal.separated_zero
