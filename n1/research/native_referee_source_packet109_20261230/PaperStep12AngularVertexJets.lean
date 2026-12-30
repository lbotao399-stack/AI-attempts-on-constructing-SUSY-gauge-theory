import PaperStep12ActualAnnularTrace

/-! Exact primary continuum transverse vertex algebra, before angular
averaging. External momentum is normalized by the internal radius.
The reciprocal denominator Taylor jet is verified by an exact cubic
remainder identity. Matter uses the actual two signed transfers of
the same occupied Gram and subtracts the longitudinal one. -/
noncomputable section
namespace Paper.Step12AngularVertexJets
open Paper.Step12ActualAnnularTrace

def den (v t:ℝ):ℝ:=1+2*v*t+t^2
def invJet (v t:ℝ):ℝ:=1-2*v*t+(4*v^2-1)*t^2

theorem reciprocal_jet (v t:ℝ):
    den v t*invJet v t-1 =
      t^3*((8*v^3-4*v)+(4*v^2-1)*t) := by
  unfold den invJet
  ring

/-- The exact rational inverse differs from its verified Taylor jet
by a cubic-order remainder with the same denominator. -/
theorem reciprocal_remainder (v t:ℝ) (h:den v t≠0) :
    (den v t)⁻¹-invJet v t=
      -t^3*((8*v^3-4*v)+(4*v^2-1)*t)/den v t := by
  have e:=reciprocal_jet v t
  field_simp [h]
  linarith [e]

def orbital2 (u v:ℝ):ℝ:=-4*C_A*u^2*(4*v^2-1)
def curvature2 :ℝ:=(-4)*C_A

theorem gauge_orbital_curvature (u v t:ℝ) :
    -4*C_A*u^2*invJet v t + curvature2*t^2 =
      -4*C_A*u^2+(8*C_A*u^2*v)*t+(orbital2 u v+curvature2)*t^2 := by
  unfold invJet orbital2 curvature2
  ring

/-- Actual plus-spin trace of two first variations:
2 C_A(4 u²+t²+4δ u t), δ=0 transverse or δ=1 longitudinal. -/
def matterNum (u δ t:ℝ):ℝ:=2*C_A*(4*u^2+t^2+4*δ*u*t)

def matter2 (u v δ:ℝ):ℝ:=2*C_A*(16*u^2*v^2-4*u^2+1-8*δ*u*v)

/-- Exact multiplication through degree two, retaining its higher
Taylor terms instead of dropping the denominator formally. -/
theorem matter_jet (u v δ t:ℝ):
    matterNum u δ t*invJet v t =
      8*C_A*u^2+2*C_A*(4*δ*u-8*u^2*v)*t+matter2 u v δ*t^2+
      2*C_A*(4*δ*u*(4*v^2-1)-2*v)*t^3+
      2*C_A*(4*v^2-1)*t^4 := by
  unfold matterNum invJet matter2
  ring

/-- Cos/sin phase weights 1/4 per signed transfer, hence 1/2 times
the even quadratic coefficient, on the same transverse-minus-
longitudinal Hessian. -/
theorem actual_matter_transverse_minus_longitudinal (u v:ℝ):
    (matter2 u v 0-matter2 u u 1)/2 =
      C_A*(16*u^2*v^2-16*u^4+8*u^2) := by
  unfold matter2
  ring

end Paper.Step12AngularVertexJets
#print axioms Paper.Step12AngularVertexJets.reciprocal_jet
#print axioms Paper.Step12AngularVertexJets.reciprocal_remainder
#print axioms Paper.Step12AngularVertexJets.gauge_orbital_curvature
#print axioms Paper.Step12AngularVertexJets.matter_jet
#print axioms Paper.Step12AngularVertexJets.actual_matter_transverse_minus_longitudinal
