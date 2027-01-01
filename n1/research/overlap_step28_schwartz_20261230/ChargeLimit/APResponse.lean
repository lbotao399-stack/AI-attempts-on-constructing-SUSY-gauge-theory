import ChargeLimit.APGreen
import ChargeLimit.APContact
import ChargeLimit.APAlong

/-! Exact finite Hessian for any Taylor pair of Wilson vertices. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker
open Dispersion (mass sine symbol energy)
variable {z w : Phase}
variable {B C X Y F G : FieldOp N}

def oneHop (z : Phase) (P : Block) :=
  (spin (g z) * vertex z z P).trace / 2

def twoHop (z w : Phase) (P Q : Block) :=
  (spin (g z) * contact z w P Q).trace / 2 -
    (spin (g z) * vertex z w P * (spin (g w) * vertex w z Q)).trace / 4

def response (cut : Lattice N) (A : Tree.Links N) : ℂ :=
  ↑(Thermal.Vacuum.curvature cut (Tree.lift A))

theorem formula {A : Tree.Links N} (a : Along cut A B C) :
    response cut A = ∑ p, (oneHop (frequency p) (slice cut C p p) +
      ∑ q, twoHop (frequency p) (frequency q) (slice cut B p q) (slice cut B q p)) := by
  obtain ⟨X,Y,e⟩ := equations a
  rw [response,curvature]
  change pair (D cut)⁻¹ _ _ = _
  rw [pair,g_trace,g_bubble,Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [e.contact_eq,Matrix.mul_add,Matrix.mul_sum,trace_add,trace_sum,add_div]
  simp only [twoHop,oneHop,e.vertex_eq,Finset.sum_sub_distrib,Finset.sum_div]
  ring

end ChargeLimit.Screening
