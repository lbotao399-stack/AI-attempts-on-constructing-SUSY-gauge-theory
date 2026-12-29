import XuGap.ActualStationaryAPRelativeChart948
import XuGap.ActualStationaryWeightedGramProduct948

/-! Actual same endpoint short-phase normalized open row. A literal
countable coefficient roster pays one common exponential factor,
not one error per row label/site. Physical marked coefficients
remain the IDENTICAL evaluated coefficients in the two reads. -/
noncomputable section
namespace XuGap.ActualStationaryAPRootedRow948
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (Slot)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPActualRelative948 XuGap.ActualStationaryAPRelativeChart948
open XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryAPOriginalSite948 
variable {n:ℕ} [NeZero n] {L:Type*}

def phaseDelta (ap:Fin 4→Bool) (x:Slot n) (r s:Index) (c:ℂ):ℂ:=
  c*((originalAPSign ap x.1 s)⁻¹*originalAPSign ap x.1 r-1)

theorem phaseDelta_price (ap:Fin 4→Bool) (x:Slot n) (r s:Index)
    (he:physicalEndpoint x.1 r=physicalEndpoint x.1 s) (hs:indexNatLength s ≤ indexNatLength r)
    (a b R:ℝ) (hab:b<a) (hR:(indexNatLength r:ℝ)≤R) (c:ℂ) (w:ℝ) (hw:0≤w):
    w*(‖phaseDelta ap x r s c‖*Real.exp (b*R))≤
      2*Real.exp (-(a-b)*(n:ℝ)/2)*(w*(‖c‖*Real.exp (a*R))) :=by
  unfold phaseDelta
  rw [←relative_chart ap x.1 r s he]
  have h:=mul_le_mul_of_nonneg_left (actual_open_phase_error ap x.1 r s he hs a b R hab hR c) hw
  calc
    _≤w*(2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c‖*Real.exp (a*R))):=h
    _=_:=by ring

theorem phaseDelta_tsum_price (ap:Fin 4→Bool) (x:Slot n) (s:Index)
    (r:L→Index) (c:L→ℂ) (R w:L→ℝ) (a b:ℝ) (hab:b<a)
    (he:∀ l,physicalEndpoint x.1 (r l)=physicalEndpoint x.1 s)
    (hs:∀ l,indexNatLength s ≤ indexNatLength (r l)) (hR:∀ l,(indexNatLength (r l):ℝ)≤R l)
    (hw:∀ l,0≤w l)
    (hSum:Summable (fun l=>w l*(‖c l‖*Real.exp (a*R l)))):
    (∑' l,w l*(‖phaseDelta ap x (r l) s (c l)‖*Real.exp (b*R l)))≤
      2*Real.exp (-(a-b)*(n:ℝ)/2)*(∑' l,w l*(‖c l‖*Real.exp (a*R l))) :=by
  let q:=2*Real.exp (-(a-b)*(n:ℝ)/2)
  have hL:∀ l,w l*(‖phaseDelta ap x (r l) s (c l)‖*Real.exp (b*R l))≤
      q*(w l*(‖c l‖*Real.exp (a*R l))):=fun l=>phaseDelta_price ap x (r l) s (he l) (hs l) a b (R l) hab (hR l) (c l) (w l) (hw l)
  have hQ:=hSum.mul_left q
  have hS:=Summable.of_nonneg_of_le (fun l=>mul_nonneg (hw l) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))) hL hQ
  calc
    _≤∑' l,q*(w l*(‖c l‖*Real.exp (a*R l))):=hS.tsum_le_tsum hL hQ
    _=_:=tsum_mul_left

theorem phaseDelta_row_col (ap:Fin 4→Bool)
    (s:Slot n→Slot n→Index) (r:Slot n→Slot n→L→Index)
    (c:Slot n→Slot n→L→ℂ) (R w:Slot n→Slot n→L→ℝ)
    (a b C:ℝ) (hab:b<a)
    (he:∀ i j l,physicalEndpoint i.1 (r i j l)=physicalEndpoint i.1 (s i j))
    (hs:∀ i j l,indexNatLength (s i j) ≤ indexNatLength (r i j l))
    (hR:∀ i j l,(indexNatLength (r i j l):ℝ)≤R i j l)
    (hw:∀ i j l,0≤w i j l)
    (hSum:∀ i j,Summable (fun l=>w i j l*(‖c i j l‖*Real.exp (a*R i j l))))
    (hRow:∀ i,∑ j,∑' l,w i j l*(‖c i j l‖*Real.exp (a*R i j l))≤C)
    (hCol:∀ j,∑ i,∑' l,w i j l*(‖c i j l‖*Real.exp (a*R i j l))≤C):
    (∀ i,∑ j,∑' l,w i j l*(‖phaseDelta ap i (r i j l) (s i j) (c i j l)‖*Real.exp (b*R i j l))
      ≤2*Real.exp (-(a-b)*(n:ℝ)/2)*C)∧
    (∀ j,∑ i,∑' l,w i j l*(‖phaseDelta ap i (r i j l) (s i j) (c i j l)‖*Real.exp (b*R i j l))
      ≤2*Real.exp (-(a-b)*(n:ℝ)/2)*C):=by
  let q:=2*Real.exp (-(a-b)*(n:ℝ)/2)
  have hq:0≤q:=by dsimp [q];positivity
  have H (i j:Slot n):=phaseDelta_tsum_price ap i (s i j) (r i j) (c i j) (R i j) (w i j) a b hab
    (he i j) (hs i j) (hR i j) (hw i j) (hSum i j)
  constructor
  · intro i
    calc
      _≤∑ j,q*(∑' l,w i j l*(‖c i j l‖*Real.exp (a*R i j l))):=Finset.sum_le_sum fun j _=>H i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hRow i) hq
  · intro j
    calc
      _≤∑ i,q*(∑' l,w i j l*(‖c i j l‖*Real.exp (a*R i j l))):=Finset.sum_le_sum fun i _=>H i j
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hCol j) hq

end XuGap.ActualStationaryAPRootedRow948
end
#print axioms XuGap.ActualStationaryAPRootedRow948.phaseDelta_price
#print axioms XuGap.ActualStationaryAPRootedRow948.phaseDelta_tsum_price
#print axioms XuGap.ActualStationaryAPRootedRow948.phaseDelta_row_col
