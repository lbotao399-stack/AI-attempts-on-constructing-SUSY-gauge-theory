import TargetCenteredSusceptibility.Fitted

/-! The zero Fourier coefficient of the original lattice correlation, including the diagonal pairs. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
open TargetReconstruction
variable {N : ℕ+} {c : SU2 → ℝ}
variable {Z : Matrix Paper.Field Paper.Field ℂ}

def labels (u v : Bool) : Fin 2 → Paper.Field := ![.bilinear u,.bilinear v]

def zeroMode (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (u v : Bool) : ℂ :=
  latticeCorrelation (N:=N) a β c Z (labels u v) (fun _ => 1)

theorem reading (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z) (u v : Bool) :
    zeroMode N a β c Z u v =
      (a:ℂ)^8 * read N β c hc (column N Z u * column N Z v) := by
  let f (x : Lattice N × Lattice N) :=
    (a:ℂ)^8 * read N β c hc (site Z u x.1 * site Z v x.2)
  calc
    _ = ∑ x, f x := by
      unfold zeroMode latticeCorrelation
      refine Fintype.sum_equiv (finTwoArrowEquiv _) _ f ?_
      intro x
      simp only [mul_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        labels]
      change (a:ℂ)^8 * expectation β c (fun U =>
        (∑ k, Z (.bilinear u) k • latticeField (x 0) U k) *
        (∑ k, Z (.bilinear v) k • latticeField (x 1) U k)) = _
      simp_rw [row h]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f,column, Finset.sum_mul, Finset.mul_sum, map_sum]
      exact Finset.sum_comm

theorem matching (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Blocks Z)
    (r : Bool → ℂ) (hr : ∀ v, ∑ u, r u * Z (.bilinear u) (.bilinear v) = 1) :
    (a:ℂ)^8 * actualShiftSecond N β c =
      (1/8 : ℂ) * ∑ u, ∑ v, (r u * r v) * zeroMode N a β c Z u v := by
  rw [second_read _ _ hc,← recover N r hr,pow_two]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,smul_eq_mul,reading _ _ _ hc h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.labels
#print axioms TargetCenteredSusceptibility.zeroMode
#print axioms TargetCenteredSusceptibility.reading
#print axioms TargetCenteredSusceptibility.matching
