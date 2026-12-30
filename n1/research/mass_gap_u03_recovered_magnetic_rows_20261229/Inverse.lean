import Recovered.Product

/-! A computed inverse Taylor jet with the true zero-order inverse. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "Jt" => Jet (R := Mat)
variable {X Y U V H D Q Z : Jet (R := Matrix I I ℂ)} {a b c d e q : ℝ}
variable {J : Matrix I I ℂ}

def inverseJet (Z : Jt) (L : Mat) : Jt :=
  ⟨L, -(L*Z.c1*L), L*Z.c1*L*Z.c1*L - L*Z.c2*L⟩

theorem inverse_right (h : Z.c0*J=1) :
    mul Z (inverseJet Z J) = one := by
  apply jet_ext
  · exact h
  · change Z.c0 * -(J*Z.c1*J) + Z.c1*J = 0
    rw [mul_neg,← mul_assoc,← mul_assoc,h,one_mul,neg_add_cancel]
  change Z.c0 * (J*Z.c1*J*Z.c1*J - J*Z.c2*J) + Z.c1 * -(J*Z.c1*J) + Z.c2*J = 0
  simp only [mul_sub,mul_neg,← mul_assoc,h,one_mul]
  noncomm_ring

def inversePrice (q a b : ℝ) := b+b*a*b+b*a*b*a*b*q

omit [DecidableEq I] in
theorem price_inverse (hq : 0 ≤ q) (hb : 0 ≤ b)
    (h : priced q Z a) (hJ : edges J b) :
    priced q (inverseJet Z J) (inversePrice q a b) := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,_,y,z⟩
  have e := edges_mul hb (mul_nonneg hv hq) hJ y
  have f := edges_mul hb (mul_nonneg hw hq) hJ z
  have d := edges_mul (by positivity) hb e hJ
  refine ⟨b,b*v*b,b*v*b*v*b*q+b*w*b,hb,by positivity,by positivity,?_,hJ,?_,?_⟩
  · have ha : 0 ≤ a := (show 0 ≤ u+v+w by positivity).trans t
    have e₁ : v+w ≤ a := by linarith only [hu,t]
    have e₂ : v ≤ a := by linarith only [hw,e₁]
    calc
      _ = b+b*(v+w)*b+b*v*b*v*b*q := by ring
      _ ≤ inversePrice q a b := by unfold inversePrice; gcongr
  · exact widen (edges_neg d) (le_of_eq (by ring))
  have m := edges_mul (by positivity) (mul_nonneg hv hq) d y
  have u₁ := edges_mul (by positivity) hb m hJ
  have u₂ := edges_mul (by positivity) hb f hJ
  exact widen (edges_sub u₁ u₂) (le_of_eq (by ring))

#print axioms XuGap.MagneticGrid.Recovered.inverseJet
#print axioms XuGap.MagneticGrid.Recovered.inverse_right
#print axioms XuGap.MagneticGrid.Recovered.inversePrice
#print axioms XuGap.MagneticGrid.Recovered.price_inverse

end XuGap.MagneticGrid.Recovered
end
