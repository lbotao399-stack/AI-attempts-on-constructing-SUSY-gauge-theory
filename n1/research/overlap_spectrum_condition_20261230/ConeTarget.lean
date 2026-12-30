import ConeClaim

/-!
# A closed-set criterion for the joint translation spectrum
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

def Numerical (T : Theory) (S : Set E4) : Prop :=
  ∀ v : T.U.smooth, ‖(v : T.H)‖ = 1 →
    (WithLp.equiv 2 _).symm (fun μ => (⟪(v : T.H),(T.U.P μ v : T.H)⟫_ℂ).re) ∈ S

def Support : Prop :=
  ∀ {T : Theory} {S : Set E4}, IsClosed S → Numerical T S → T.U.SpectrumIn S

#print axioms SUSYCone.Numerical
#print axioms SUSYCone.Support
end SUSYCone
