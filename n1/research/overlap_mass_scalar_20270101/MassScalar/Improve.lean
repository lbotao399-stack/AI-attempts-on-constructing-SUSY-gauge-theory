import LatticeDag.Charges

/-! LocalStress.CurrentSum, CurlBoundary and VariationDensity with parity alone on R. Keep the full spatial boundary and the causal margin. -/

noncomputable section

open Filter Topology Set Function
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Charges LocalStress
namespace MassScalar

variable {T : Theory}

theorem sum_currents (s : CurrentVariationsT T) (a b : Fin 2) :
    T.δb b (T.J 0 a) + T.δ a (T.Jb 0 b) =
      (T.a : ℂ) • ∑ ν, tm ν a b •
        ((2:ℂ) • T.Θ 0 ν + (1/2:ℂ) • T.C3 0 ν) := by
  rw [s.δbJ,s.δJb,← smul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← smul_add]
  congr 1
  module

theorem in_frame (s : CurrentVariationsT T) (a b : Fin 2) :
    T.δb b (T.J 0 a) + T.δ a (T.Jb 0 b) =
      (-2*(T.a : ℂ)) • (∑ ν, pauli ν a b • T.momentumDensity ν) +
      (T.a : ℂ) • (∑ ν, tm ν a b • ((1/2:ℂ) • T.C3 0 ν)) := by
  rw [sum_currents s]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_add, smul_add, smul_comm (tm ν a b) (2:ℂ), density_frame]
  module

theorem curl_boundary (F : Fields T) (gl : Locality T) (ev : ∀ μ, T.par (T.R μ) = T.R μ) (V : T.L) {h f : Test} {ρ τ r : ℝ}
    (d : InDiamond ρ h) (m : 2 * ρ + τ < r) (uf : ChargeProfile τ r f)
    (ν : Fin 4) :
    T.field (T.C3 0 ν) f * T.field V h = T.field V h * T.field (T.C3 0 ν) f := by
  simp only [Theory.C3, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j = 0
  · simp [hj,repeated_time]
  · rw [F.field_der _ _ _ _ (spatialDer_apply j f)]
    simp only [smul_mul_assoc,mul_smul_comm,
      gl.local_even (T.R k) V (ev k) _ _ (derivative_separated uf d m hj)]

theorem local_density (s : CurrentVariationsT T) (F : Fields T) (gl : Locality T)
    (ev : ∀ μ, T.par (T.R μ) = T.R μ) {h f : Test} {ρ τ r : ℝ} (d : InDiamond ρ h)
    (m : 2*ρ + τ < r) (uf : ChargeProfile τ r f) (a b : Fin 2) (V : T.L) :
    let A := action (T.field V h)
    A (T.field (T.δb b (T.J 0 a)) f) + A (T.field (T.δ a (T.Jb 0 b)) f) =
    (-2*(T.a : ℂ)) • ∑ ν, pauli ν a b • A (T.field (T.momentumDensity ν) f) := by
  let A := action (T.field V h)
  let L := A.comp (smear T f)
  have z (ν) : L (T.C3 0 ν) = 0 :=
    sub_eq_zero.mpr (curl_boundary F gl ev V d m uf ν)
  have eq := congrArg L (in_frame s a b)
  simp only [map_add, map_smul, map_sum, z, smul_zero, Finset.sum_const_zero, add_zero] at eq
  exact eq

end MassScalar

#print axioms MassScalar.sum_currents
#print axioms MassScalar.in_frame
#print axioms MassScalar.curl_boundary
#print axioms MassScalar.local_density
