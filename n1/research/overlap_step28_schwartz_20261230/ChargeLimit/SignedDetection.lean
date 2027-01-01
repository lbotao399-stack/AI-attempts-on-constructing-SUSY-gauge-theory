import ChargeLimit.SignedPair
import ChargeLimit.IntegratedSign

/-! A single unamputated gluino detects the integrated gauge response on a nontrivial stripe. -/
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

open Adapter (lane)

lemma row_read (x : Lattice N) (α s : Fin 4) (g : Fin 4 → Fin 3 → ℝ) (a : Fin 3) :
    test 1 (Center.row (matrix 1) (x,s,a)) (Adapter.row x α g) =
      Born.slash (lane g a) α s := by
  rw [test,LinearMap.smul_apply,smul_eq_mul,frame_apply,
    parts (V:=1) trivial_regular,Adapter.extract,mul_smul_comm,mul_one,map_smul,
    smul_eq_mul,mul_left_comm]
  change _ * ((vacuum (1:GaugeField N))⁻¹ * vacuum 1) = _
  rw [inv_mul_cancel₀ (cold N),mul_one]

theorem detect (x : Lattice N) (α : Fin 4) (g : Fin 4 → Fin 3 → ℝ)
    {i : Fin 4} {a : Fin 3} (h : g i a ≠ 0) :
    ∃ q, test 1 (gluino q) (Adapter.row x α g) ≠ 0 := by
  by_contra! he
  have hz (s : Fin 4) : Born.slash (lane g a) α s = 0 := by
    rw [← row_read x α s g a,← map_eq,Center.row,map_sum]
    simp only [map_smul,map_eq,he,smul_zero,Finset.sum_const_zero]
  have hh := congrArg (fun M : Cube.Mat => M α α) (Born.slash_square (lane g a))
  have hn : lane g a ≠ 0 := fun eq => h (congrArg (fun v : Paper.Space => v i) eq)
  apply Born.radius_ne hn
  simpa [Matrix.mul_apply,hz,eq_comm] using hh

theorem stripe (hn : 1 < N.val) :
    ∃ x, ∀ α, ∃ q, test 1 (gluino q) (Model.gauge (Tree.stripeField N) x α) ≠ 0 := by
  obtain ⟨i,x,hi⟩ := Tree.work_ne (Tree.stripe_transverse N) (Tree.stripe_active hn)
  refine ⟨x,fun α => detect x α (fun i a => Tree.symmetricForce (Tree.stripeField N a) i x)
    (i:=i) (a:=0) ?_⟩
  simpa [Tree.stripeField] using hi

end Signed

end ChargeLimit.Thermal
