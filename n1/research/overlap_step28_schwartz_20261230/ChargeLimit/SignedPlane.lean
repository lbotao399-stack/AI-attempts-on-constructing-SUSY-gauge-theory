import ChargeLimit.SignedPair
import ChargeLimit.SignedRows
import ChargeLimit.IntegratedProjection

/-! Realize the algebraic response probes by actual external fermion letters, including moving amputation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open Dispersion (probe)

lemma external_cont (hc : IsCutoff c) (k : Tangent P A) (u : Component N → ℂ) :
    Weak (fun t => external u (P t)) := by
  have ht := (Model.velocity k).operator hc
  simp only [Center.operator,Model.path,TreeHaar.product] at ht
  have hm : ContinuousAt (fun t => matrix (P t)) 0 := continuousAt_const.mul ht
  have he (i j) := ((continuous_id (X:=FieldOp N)).matrix_elem i j).continuousAt.comp hm
  intro φ
  simp only [external,Center.row,map_sum,map_smul,smul_eq_mul]
  exact tendsto_finsetSum _ fun p _ => tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun q _ => (he p q).tendsto.mul tendsto_const_nhds)

lemma test_symbol (h : Regular V) (hn : vacuum V ≠ 0) (u : Component N → ℂ)
    (v w : ℂ) (A : Tree.Links N) (x : Lattice N) (α : Fin 4) :
    test V (external u V) (Model.symbol v w A x α) =
      probe u (Model.symbol v w A x α) := by
  simp only [Model.symbol,Model.gauge,Adapter.row,turnField,Adapter.spin,Center.row,
    map_add,map_smul,map_sum,letter h hn u]

theorem amputated (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4) :
    CResponds (fun β t => ratio β hc (Tree.response β hc v w x α)
      (external u (P t)) (P t)) (probe u (Model.symbol v w A x α)) := by
  rw [← test_symbol (V:=1) trivial_regular (cold N)]
  exact equations (B:=external u) hc hP k (external_cont hc k u) v w x α

theorem frozen (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A)
    (u : Component N → ℂ) (v w : ℂ) (x : Lattice N) (α : Fin 4) :
    CResponds (fun β t => ratio β hc (Tree.response β hc v w x α)
      (external u 1) (P t)) (probe u (Model.symbol v w A x α)) := by
  rw [← test_symbol (V:=1) trivial_regular (cold N)]
  exact equations (B:=fun _ => external u 1) hc hP k (Weak.const _) v w x α

end Signed

end ChargeLimit.Thermal
