import XuGap.MagneticDiracGreen947
namespace XuGap.MagneticNegativeFlux947
noncomputable section
open scoped InnerProductSpace
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticPhysicalSeam947

/-- Literal Majorana antiunitary is a real linear isometry. It exchanges
the two charged line sectors and preserves chirality. -/
theorem spinJ_norm (v:Spin) : ‖spinJ v‖=‖v‖ := by
  have h : ‖spinJ v‖^2=‖v‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_four,spinJ,norm_star,norm_neg]
    ring
  nlinarith [norm_nonneg (spinJ v),norm_nonneg v]

def spinJReal : Spin→ₗᵢ[ℝ]Spin where
  toLinearMap := {
    toFun:=spinJ
    map_add':=spinJ_add
    map_smul':=by
      intro r v
      change spinJ ((r:ℂ) • v)=(r:ℂ) • spinJ v
      rw [spinJ_smul,Complex.star_def,Complex.conj_ofReal] }
  norm_map':=spinJ_norm

theorem spinJ_contDiff (r:WithTop ℕ∞) : ContDiff ℝ r spinJ :=
  spinJReal.toContinuousLinearMap.contDiff

theorem spinJ_gamma (i:Fin 4) (v:Spin) : spinJ (gamma i v)=gamma i (spinJ v) := by
  fin_cases i
  · exact spinJ_g1 v
  · exact spinJ_g2 v
  · exact spinJ_g3 v
  · exact spinJ_g4 v

/-- Actual negative charge magnetic connection and transition, with the
opposite flux in BOTH planes. They are the complex conjugates of the
positive ones; no negative occupancy/flux identification is used. -/
def negativeC (m n:ℕ) (i:Fin 4) (x:MagCoord) : ℂ := star (magneticC m n i x)

def negativePhase (m n:ℕ) (k:Fin 4) (x:MagCoord) : ℂ := star (phase m n k x)

def negativeD (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord) : Spin :=
  gamma i (cov (negativeC m n) i f x)+gamma j (cov (negativeC m n) j f x)

theorem spinJ_partial (f:MagCoord→Spin) (i:Fin 4) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    pD i (spinJ ∘ f) x=spinJ (pD i f x) := by
  unfold pD
  have h := spinJReal.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  rw [show spinJ ∘ f = spinJReal.toContinuousLinearMap ∘ f by rfl,h.fderiv]
  rfl

theorem spinJ_negative_cov (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    cov (magneticC m n) i (spinJ ∘ f) x=spinJ (cov (negativeC m n) i f x) := by
  unfold cov negativeC
  rw [spinJ_partial f i x hf,spinJ_add,spinJ_smul,star_star]
  rfl

theorem spinJ_negative_D (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    D m n i j (spinJ ∘ f) x=spinJ (negativeD m n i j f x) := by
  unfold D negativeD
  rw [spinJ_negative_cov m n i f x hf,spinJ_negative_cov m n j f x hf,spinJ_add,spinJ_gamma,spinJ_gamma]

theorem spinJ_negative_seam (m n:ℕ) (f:MagCoord→Spin)
    (hs:∀ k x,f (x+e k)=negativePhase m n k x • f x) :
    ∀ k x,(spinJ ∘ f) (x+e k)=phase m n k x • (spinJ ∘ f) x := by
  intro k x
  unfold Function.comp
  rw [hs,spinJ_smul,negativePhase,star_star]

end
end XuGap.MagneticNegativeFlux947
#print axioms XuGap.MagneticNegativeFlux947.spinJ_norm
#print axioms XuGap.MagneticNegativeFlux947.spinJ_contDiff
#print axioms XuGap.MagneticNegativeFlux947.spinJ_gamma
#print axioms XuGap.MagneticNegativeFlux947.spinJ_partial
#print axioms XuGap.MagneticNegativeFlux947.spinJ_negative_cov
#print axioms XuGap.MagneticNegativeFlux947.spinJ_negative_D
#print axioms XuGap.MagneticNegativeFlux947.spinJ_negative_seam
