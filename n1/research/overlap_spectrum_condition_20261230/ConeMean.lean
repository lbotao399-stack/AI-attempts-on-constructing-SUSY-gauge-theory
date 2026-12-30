import GoT.Lib.Energy

/-!
# Momentum expectations on translation-smooth vectors
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

def mean (T : Theory) (v : T.U.smooth) : E4 :=
  (WithLp.equiv 2 _).symm fun μ => (⟪(v : T.H),(T.U.P μ v : T.H)⟫_ℂ).re

theorem mean_apply (T : Theory) (v : T.U.smooth) (μ : Fin 4) :
    mean T v μ = (⟪(v : T.H),(T.U.P μ v : T.H)⟫_ℂ).re := rfl

theorem mean_real (v : T.U.smooth) (μ : Fin 4) :
    (mean T v μ : ℂ) = ⟪(v : T.H),(T.U.P μ v : T.H)⟫_ℂ := by
  have a := Energy.P_symm T.U μ v v
  have i := congrArg Complex.im
    ((inner_conj_symm (v : T.H) (T.U.P μ v : T.H)).trans a)
  apply Complex.ext
  · rfl
  · simp only [Complex.conj_im] at i
    rw [Complex.ofReal_im,a]
    linarith

#print axioms SUSYCone.mean
#print axioms SUSYCone.mean_apply
#print axioms SUSYCone.mean_real
end SUSYCone
