import XuGap.OriginalLinearMixedCutoff944
import XuGap.OriginalLinearStackedCutoff944

/-! Original mixed curvature path moments have the exact opposing
L powers. Stacked actual gauge-local commutator cost C²/ell²,
independent of number of patches or fine volume. -/
namespace XuGap
noncomputable section
open scoped BigOperators
variable {I J A E F:Type*} [Fintype I] [Fintype J] [Fintype A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem originalLinearIMSRate944 (K:I→J→E→L[ℝ] F)
    (δ:A→I→J→ℝ) (v:A→J→E) (z:J→ℝ)
    (hz:∀ j,0≤z j) (hv:∀ α j,‖v α j‖=z j)
    (d:I→J→ℝ) (hd:∀ i j,0≤d i j)
    (ell L C:ℝ) (hell:0<ell) (hL:0<L) (hC:0≤C)
    (hδ:∀ i j,(∑ α,|δ α i j|^2)≤(d i j/ell)^2)
    (hr:∀ i,∑ j,d i j*‖K i j‖≤C/L^2)
    (hc:∀ j,∑ i,d i j*‖K i j‖≤C*L^2):
    ∑ i:I,‖∑ j:J,originalStackedVec944 (K i j) (fun α=>δ α i j) (fun α=>v α j)‖^2
      ≤(C/ell)^2*∑ j:J,(z j)^2 := by
  have hrow:∀ i,∑ j,(d i j/ell)*‖K i j‖≤ell⁻¹*(C/L^2):=by
    intro i
    calc
      _=ell⁻¹*(∑ j,d i j*‖K i j‖):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _≤_:=mul_le_mul_of_nonneg_left (hr i) (inv_nonneg.mpr hell.le)
  have hcol:∀ j,∑ i,(d i j/ell)*‖K i j‖≤ell⁻¹*(C*L^2):=by
    intro j
    calc
      _=ell⁻¹*(∑ i,d i j*‖K i j‖):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _≤_:=mul_le_mul_of_nonneg_left (hc j) (inv_nonneg.mpr hell.le)
  have hh:=originalStackedCutoffEnergy944 K δ v z hz hv (fun i j=>d i j/ell)
    (fun i j=>div_nonneg (hd i j) hell.le) hδ _ _ (by positivity) hrow hcol
  have he:ell⁻¹*(C/L^2)*(ell⁻¹*(C*L^2))=(C/ell)^2:=by
    field_simp [hell.ne',hL.ne'];ring
  rwa [he] at hh

#print axioms originalLinearIMSRate944
end
end XuGap
