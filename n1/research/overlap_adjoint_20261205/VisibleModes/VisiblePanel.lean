import VisibleModes.VisibleRoster

/-! A panel entry is an expectation on the same sea law of the
sublist with the indicated left and right placements. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
variable {d : ℕ}
local notation "Panel" => Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ
variable (l r : ι → (Fin d → Fin 3))

def VisibleFamily.entry (u t : Fin d → Fin 3) :=
  Y.reweight fun i => if u = l i then if t = r i then 1 else 0 else 0

def VisibleFamily.panel : Panel :=
  Matrix.of fun u t => ∫ ω, (Y.entry l r u t).source ω ∂Y.seaLaw

theorem VisibleFamily.entry_budget (u t : Fin d → Fin 3) {P : ℝ} (hp : Y.budget P) :
    (Y.entry l r u t).budget P := by
  exact Y.reweight_budget _ (fun i => by split_ifs <;> simp) hp

theorem VisibleFamily.entry_sum (w : (Fin d → Fin 3) → ℂ) (ω : Ω) :
    (Y.reweight (fun i => w (l i) * conj (w (r i)))).source ω =
      ∑ u, ∑ t, w u * conj (w t) * (Y.entry l r u t).source ω := by
  simp only [VisibleFamily.source,VisibleFamily.reweight,VisibleFamily.entry,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d → Fin 3)) (t := Finset.univ (α := ι))]
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,mul_assoc,Finset.sum_ite_irrel,Finset.sum_const_zero]

theorem VisibleFamily.panel_sum (hr : 0 < s.rho) {P : ℝ} (hp : Y.budget P)
    (w : (Fin d → Fin 3) → ℂ) :
    (∫ ω, (Y.reweight (fun i => w (l i) * conj (w (r i)))).source ω ∂Y.seaLaw) =
      visible_mix w (Y.panel l r) := by
  have a (u t : Fin d → Fin 3) : Integrable
      (fun ω => w u * conj (w t) * (Y.entry l r u t).source ω) Y.seaLaw :=
    ((Y.entry l r u t).finite_source hr (Y.entry_budget l r u t hp)).const_mul _
  simp_rw [Y.entry_sum l r w]
  rw [integral_finset_sum _ (fun u _ => integrable_finset_sum _ fun t _ => a u t)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finset_sum _ fun t _ => a u t]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

#print axioms XuGap.VisibleFamily.entry
#print axioms XuGap.VisibleFamily.panel
#print axioms XuGap.VisibleFamily.entry_budget
#print axioms XuGap.VisibleFamily.entry_sum
#print axioms XuGap.VisibleFamily.panel_sum
end XuGap
