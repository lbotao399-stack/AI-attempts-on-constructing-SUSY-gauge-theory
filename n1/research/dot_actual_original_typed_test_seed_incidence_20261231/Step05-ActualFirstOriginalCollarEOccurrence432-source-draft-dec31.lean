import ActualOriginalCollarConvolution432
import Paper.Step02
import Mathlib.Tactic

/-! Original startup (not independent flat c=1 specialization):
literal autocorrelation collar at the ACTUAL bare physical plaquette.
Good E is its positive logarithmic remainder, split equally among
four physical anchors. Flag-touching whole factor is retained once,
even at zeros, no log. Native derivative source separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper ActualOriginalCollarConvolution432
open scoped BigOperators

def actualOriginalCollarRadiusSq432 (u:Paper.SU2):ℝ:=2-traceCoord u

def actualOriginalCollarMultiplier432 (κ:ℝ)(u:Paper.SU2):ℝ:=
  collar u/collar 1*Real.exp (κ*actualOriginalCollarRadiusSq432 u)

def actualOriginalCollarGoodE432 (κ:ℝ)(u:Paper.SU2):ℝ:=
  Real.log (collar u/collar 1)+κ*actualOriginalCollarRadiusSq432 u

theorem actualOriginalCollarGoodE_exp432 (κ:ℝ)(u:Paper.SU2)
    (h0:0<collar 1)(hu:0<collar u):
    Real.exp (actualOriginalCollarGoodE432 κ u)=
      actualOriginalCollarMultiplier432 κ u:=by
  unfold actualOriginalCollarGoodE432 actualOriginalCollarMultiplier432
  rw [Real.exp_add,Real.exp_log (div_pos hu h0)]

def actualOriginalCollarAnchorE432 (κ:ℝ)(u:Paper.SU2)(_a:Fin 4):ℂ:=
  (actualOriginalCollarGoodE432 κ u/4:ℝ)

theorem actualOriginalCollarAnchorE_sum432 (κ:ℝ)(u:Paper.SU2):
    (∑a:Fin 4,actualOriginalCollarAnchorE432 κ u a)=
      (actualOriginalCollarGoodE432 κ u:ℂ):=by
  simp [actualOriginalCollarAnchorE432]
  ring

/-- Literal bare face, not the repaired projection or auxiliary heat.
The original selected Good predicate is external to this numerical
entry; fixed original four anchors retained. -/
def actualOriginalBareCollarE432 {N:ℕ+}(U:Paper.GaugeField N)
    (κ:ℝ)(x:Paper.Lattice N)(i j:Fin 4)(a:Fin 4):ℂ:=
  actualOriginalCollarAnchorE432 κ (Paper.plaquette U x i j) a

def actualOriginalBareCollarForced432 {N:ℕ+}(U:Paper.GaugeField N)
    (κ:ℝ)(x:Paper.Lattice N)(i j:Fin 4):ℝ:=
  actualOriginalCollarMultiplier432 κ (Paper.plaquette U x i j)

theorem actualOriginalBareCollarE_reconstruct432 {N:ℕ+}
    (U:Paper.GaugeField N)(κ:ℝ)(x:Paper.Lattice N)(i j:Fin 4)
    (h0:0<collar 1)(hu:0<collar (Paper.plaquette U x i j)):
    Complex.exp (∑a:Fin 4,actualOriginalBareCollarE432 U κ x i j a)=
      (actualOriginalBareCollarForced432 U κ x i j:ℂ):=by
  unfold actualOriginalBareCollarE432 actualOriginalBareCollarForced432
  rw [actualOriginalCollarAnchorE_sum432,←Complex.ofReal_exp,
    actualOriginalCollarGoodE_exp432 κ _ h0 hu]

/-- Even at zero original collar, this forced value is zero without
computing a logarithm. The physical owner/disjoint roster is external. -/
theorem actualOriginalCollarForced_zero432 (κ:ℝ)(u:Paper.SU2)
    (hu:collar u=0):actualOriginalCollarMultiplier432 κ u=0:=by
  simp [actualOriginalCollarMultiplier432,hu]

/-- Original whole flag-touching extra multiplier from same law.
The actual convolution maximum at identity and radius≤2 are the
existing mathematical physical receipts, not inferred from positivity. -/
theorem actualOriginalCollarForced_cap432 (κ:ℝ)(u:Paper.SU2)
    (hκ:0≤κ)(h0:0<collar 1)(hu:0≤collar u)(hmax:collar u≤collar 1)
    (hr:actualOriginalCollarRadiusSq432 u≤4):
    actualOriginalCollarMultiplier432 κ u≤Real.exp (4*κ):=by
  have hquot:collar u/collar 1≤1:=(div_le_iff₀ h0).2 (by simpa using hmax)
  unfold actualOriginalCollarMultiplier432
  calc
    _≤1*Real.exp (κ*actualOriginalCollarRadiusSq432 u):=
      mul_le_mul_of_nonneg_right hquot (Real.exp_nonneg _)
    _≤Real.exp (4*κ):=by
      rw [one_mul]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hr hκ]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalBareCollarE_reconstruct432
