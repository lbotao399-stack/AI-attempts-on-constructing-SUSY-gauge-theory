import ChargeLimit.Periodic.Scale
import ChargeLimit.Periodic.Copies

/-! The exact complex extension along a real harmonic, including the reversed neighbour and the full background inverse. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate

structure Probe where
  N : ℕ+
  i : Fin 4
  j : Fin 4
  c : Root
  s : Bool

namespace Probe

variable (p : Probe)

def length := (p.N.val:ℝ)
def mass (m : ℝ) := mesh p.N * m
def line (t : ℂ) : Pair := t • RealWave.direction p.s
def R (t : ℂ) := RealWave.forward p.N p.c p.i p.j 1 (p.line t)
def L (t : ℂ) := RealWave.backward p.N p.c p.i p.j 1 (p.line t)
def W (t : ℂ) := RealWave.wilsonOp p.N p.c p.i p.j 1 (p.line t)
def G (h : ℝ) (t : ℂ) := RealWave.scalar p.N p.c p.i p.j h 1 (p.line t)
def T (h : ℝ) (t : ℂ) := RealWave.regulate p.N p.c p.i p.j h 1 (p.line t)
def S (h : ℝ) (t : ℂ) :=
  1 + p.T h t + p.T h t * p.T h t + p.T h t * p.T h t * p.T h t
def Q (h : ℝ) (t : ℂ) := RealWave.tensor p.N p.c p.i p.j h 1 (p.line t)

lemma ge_one : 1 ≤ p.length := period_ge _
lemma pos : 0 < p.length := zero_lt_one.trans_le p.ge_one
lemma mass_pos (hm : 0 < m) : 0 < p.mass m := physical_pos _ hm
lemma origin : p.line 0 = 0 := zero_smul _ _
lemma real_axis (r : ℝ) : p.line r = RealWave.pathAt p.s r := by
  rw [line,RealWave.pathAt,Complex.coe_smul]

lemma reverse (t : ℂ) : p.L t = (p.R (conj t))ᴴ := by
  have he : RealWave.reflect (p.line t) = p.line (conj t) := by
    have hh := RealWave.invariant p.s 1
    rw [RealWave.pathAt,one_smul] at hh
    rw [line,line,show RealWave.reflect (t • RealWave.direction p.s) =
        conj t • RealWave.reflect (RealWave.direction p.s) by simp [RealWave.reflect,Prod.smul_mk],hh]
  rw [L,RealWave.backward,he,R]

lemma gradient_zero : p.R 0 =
    slot (Equiv.refl _) (fun k => of fun a _ => -diff 1 (momentum k) a) := by
  rw [R,origin,RealWave.zero_pair,RealWave.forward_re]
  exact (FiniteDet.gradient_ok p.N p.c p.i p.j 1 0).value

lemma wilson_zero : p.W 0 = slot (Equiv.refl _) (fun k => maxwell 1 (momentum k)) := by
  rw [W,origin,RealWave.zero_pair]
  have hv := (FiniteDet.faces_ok p.N p.c p.i p.j 1 0).value
  simp only [FiniteDet.flat,wilson,bare_eq] at hv
  exact hv

end Probe

end ChargeLimit.VectorLoop.WindowBound
