import ActualOldNativeScheduledRawMismatchContour432
/-! The exact original local mismatch cap is a quadratic weak-field term
plus one weak-field times exponential tail, with two explicit fixed-stage
constants independent of box radius and both periods. No asymptotic
replacement of the actual row formula. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (η Kf Kn Ke Kc:ℝ)(K:ℕ)
local notation "H" => actualOldNativeLiftGeom432 (η/2)
local notation "G" => actualOldNativeLiftGeom432 η
local notation "C0" => actualOldNativeMColCap432 step.L η Kf Kn
local notation "Elinear" => (Real.sqrt row.cdfine+actualOldNativeFineEllCap432 η Ke)*4+
    Real.sqrt step.κ*(1+5*(K:ℝ))
local notation "Dlinear" => 72*(step.L:ℝ)^2*Kf*(2*(step.L:ℝ)/η+2*step.L)*H+24*Kn*(2/η)*H
local notation "Dtail" => 72*(step.L:ℝ)^2*Kf*Real.exp η*H+24*Kn*H
local notation "FineQuad" => 8*(Real.sqrt row.cdfine+actualOldNativeFineEllCap432 η Ke)+
    24*(Fintype.card HistTwo:ℝ)*Ke*(2/η)*H
local notation "FineTail" => 24*(Fintype.card HistTwo:ℝ)*Ke*H
local notation "CoarseQuad" => 8*(Real.sqrt row.cdout+actualOldNativeFineEllCap432 η Kc)+
    24*(Fintype.card HistTwo:ℝ)*Kc*(2/η)*H
local notation "CoarseTail" => 24*(Fintype.card HistTwo:ℝ)*Kc*H
local notation "NoiseQuad" => Real.sqrt step.κ*(875*(K:ℝ)^2+38*K)

def actualOldNativeWeakMismatchQuadConstant432:ℝ:=
  3*(Dlinear*Elinear+C0*(FineQuad+NoiseQuad)+CoarseQuad)
def actualOldNativeWeakMismatchTailConstant432:ℝ:=
  3*(Dtail*Elinear+C0*FineTail+CoarseTail)
theorem actualOldNativeWeakMismatchQuadraticRate432(r:ℕ)(δ:ℝ)(hL:0<step.L)(hη:0<η)(hKf:0≤Kf)(hKn:0≤Kn)(hKe:0≤Ke)(hKc:0≤Kc)(hδ:0≤δ):
    3*(actualOldNativeMColDiffCap432 step.L (step.L*r) r η Kf Kn δ*
      actualOldNativeE1GlobalCap432 step row η Ke δ K+
      C0*(actualOldNativeE1FineLocalCap432 row.cdfine η Ke δ (step.L*r)+
        actualOldNativeE1NoiseLocalCap432 step.κ δ K)+
      actualOldNativeE1FineLocalCap432 row.cdout η Kc δ r)≤
      actualOldNativeWeakMismatchQuadConstant432 step row η Kf Kn Ke Kc K*δ^2+
      actualOldNativeWeakMismatchTailConstant432 step row η Kf Kn Ke Kc K*δ*Real.exp (-(η/2)*(r:ℝ)):=by
  -- Fine secondary path's actual cutoff is L*r, so its exponential is
  -- only smaller than that at r. All other terms are exact polynomial.
  have hLr:((r:ℝ))≤((step.L*r:ℕ):ℝ):=by exact_mod_cast Nat.le_mul_of_pos_left r hL
  have htail:Real.exp (-(η/2)*((step.L*r:ℕ):ℝ))≤Real.exp (-(η/2)*(r:ℝ)):=
    Real.exp_le_exp.mpr (by nlinarith)
  have hL0:(step.L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  have he:Real.exp (-(η/2)*(((step.L*r:ℕ):ℝ)-2*step.L)/step.L)=
      Real.exp η*Real.exp (-(η/2)*(r:ℝ)):=by
    rw [←Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  unfold actualOldNativeWeakMismatchQuadConstant432 actualOldNativeWeakMismatchTailConstant432
    actualOldNativeMColDiffCap432 actualOldNativeE1GlobalCap432
    actualOldNativeE1FineLocalCap432 actualOldNativeE1NoiseLocalCap432
    actualOldWeakSameCap432 actualOldWeakMixedCap432
  rw [he]
  have hnon:0≤3*C0*(24*(Fintype.card HistTwo:ℝ)*Ke*H)*δ:=by
    unfold actualOldNativeMColCap432 actualOldNativeLiftGeom432
    positivity
  have htail':0≤(3*C0*(24*(Fintype.card HistTwo:ℝ)*Ke*H)*δ)*
      (Real.exp (-(η/2)*(r:ℝ))-Real.exp (-(η/2)*((step.L*r:ℕ):ℝ))):=
    mul_nonneg hnon (sub_nonneg.mpr htail)
  have htailη:=mul_nonneg htail' hη.le
  have ha:-(η/2)*(r:ℝ)=-(η*(r:ℝ)/2):=by ring
  have hLa:-(η/2)*((step.L*r:ℕ):ℝ)=-(η*((step.L*r:ℕ):ℝ)/2):=by ring
  rw [ha,hLa] at htailη
  field_simp [hL0,hη.ne']
  ring_nf at htailη ⊢
  linarith only [htailη]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakMismatchQuadraticRate432
