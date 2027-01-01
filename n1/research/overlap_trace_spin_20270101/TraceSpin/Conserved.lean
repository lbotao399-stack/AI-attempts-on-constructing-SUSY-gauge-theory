import TraceSpin.Error
import LatticeDag.Split.Charges.Trace
import LatticeDag.Split.Charges.Supply

/-! The undotted variation of the trace error is a conserved four-vector. This calculation uses only the first current variation and the same-chirality anticommutator. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
namespace TraceSpin

variable {T : Theory}

structure ThreeT (T : Theory) : Prop where
  chiral : ∀ α, T.δb α T.φ = 0
  δR : ∀ α β β', T.δ α (T.bi T.R β β') = T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

def ThreeMultiplet (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ (a : ℝ) (r : ℂ), ThreeT (withNumbers (P.limit s).T a r 0)

def curl (T : Theory) (μ : Fin 4) := (1/2 : ℂ) • (T.δ 1 (T.J μ 0) - T.δ 0 (T.J μ 1))

theorem curl_eq (h : ThreeT T) (al : LabelAlgebraT T) (i k) :
    T.δ i (residual T T.r k) = T.bi (curl T) i k := by
  have d (a b c) := al.anti a b (T.bi T.R c k)
  simp only [h.δR,map_sub,map_smul] at d
  have q : T.bi (curl T) i k =
      (1/2 : ℂ) • (T.δ 1 (j T i k 0) - T.δ 0 (j T i k 1)) := by
    simp only [Theory.bi,curl,j,map_sum,map_smul,Finset.smul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_comm,smul_sub]
  rw [q,residual,map_sub,map_sub,map_smul]
  unfold j
  fin_cases i
  · have x := d 0 0 1
    have y := d 0 1 0
    norm_num [eps] at x y ⊢
    linear_combination (norm := module) (1/2 : ℂ) • x - (1/2 : ℂ) • y
  · have x := d 1 0 1
    have y := d 1 1 0
    norm_num [eps] at x y ⊢
    linear_combination (norm := module) (1/2 : ℂ) • x - (1/2 : ℂ) • y

theorem divergence (h : ThreeT T) (al : LabelAlgebraT T)
    (der : ∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V))
    (co : ∀ i, ∑ μ, T.der μ (T.J μ i) = 0) :
    let Y := residual T T.r
    T.dd 1 0 (T.δ 0 (Y 1)) - T.dd 0 0 (T.δ 1 (Y 1)) -
      T.dd 1 1 (T.δ 0 (Y 0)) + T.dd 0 1 (T.δ 1 (Y 0)) = 0 := by
  have v : ∑ μ, T.der μ (curl T μ) = 0 := by
    simp only [curl,map_smul,map_sub,← der,← Finset.smul_sum,Finset.sum_sub_distrib,← map_sum,
      co,map_zero,sub_zero,smul_zero]
  have k := LatticeDag.Decay.contract fun μ ν => T.der μ (curl T ν)
  rw [v,smul_zero] at k
  simp only [curl_eq h al,Theory.dd,LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Theory.bi,map_sum,map_smul]
  exact k

end TraceSpin

#print axioms TraceSpin.curl_eq
#print axioms TraceSpin.divergence
