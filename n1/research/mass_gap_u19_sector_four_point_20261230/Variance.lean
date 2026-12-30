import SectorFourth.Norm

/-! A directly observable upper bound for the squared error in any decomposition. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {l : Block T}

def err (T : Theory) (l : Block T) (c : ℂ) : ℝ :=
  (vev T (square T l)).re + ‖c‖^2 - 2 * (vev T l * conj c).re

theorem controls (h : Fields T) (l : Block T) (c : ℂ) :
    ‖vev T l - c‖^2 ≤ err T l c := by
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
  exact sub_le_sub (add_le_add_right (vac_bound h l) _) le_rfl

theorem avg_err (h : Decomposes D) (hl : bounded l) (c : ℂ) :
    Integrable (fun a => err (D.F a).theory l c) D.μ ∧
    ∫ a, err (D.F a).theory l c ∂D.μ = err T l c := by
  haveI := D.prob
  obtain ⟨hs,es⟩ := h.average (square T l) hl.square
  obtain ⟨hv,ev⟩ := h.average l hl
  have h₁ : Integrable (fun a => RCLike.re (vev (D.F a).theory (square T l)) + ‖c‖^2) D.μ :=
    hs.re.add (integrable_const (‖c‖^2))
  have h₂ := ((hv.mul_const (conj c)).re).const_mul (2:ℝ)
  refine ⟨h₁.sub h₂,?_⟩
  change (∫ a, RCLike.re (vev (D.F a).theory (square T l)) + ‖c‖ ^ 2 -
      2 * RCLike.re (vev (D.F a).theory l * conj c) ∂D.μ) = _
  rw [integral_sub h₁ h₂, integral_add hs.re (integrable_const _), integral_re hs, es,
    integral_const, integral_const_mul, integral_re (hv.mul_const _), integral_mul_const, ev]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rfl

#print axioms SectorFourth.err
#print axioms SectorFourth.controls
#print axioms SectorFourth.avg_err

end SectorFourth
end
