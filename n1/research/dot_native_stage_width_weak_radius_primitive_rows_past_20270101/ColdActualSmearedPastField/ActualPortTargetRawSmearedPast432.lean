import ActualPortTargetRawPastTame432
import ActualPortTargetCFCMarkedCorrelation432
/-! One literal raw measured local field family, with target a⁴
smearing and actual position, common Z. Input f support inside past
implies exact closed-half gauge dependence and past generator
membership, plus scalar tame. This is the physical raw source,
not auxiliary fitted retained Y or Compared. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

def actualPortTargetRawSmear432(a:ℝ)(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (l:ActualPortFieldLight432)(f:ActualPortSpace432→ℂ)(U:TargetNativeGaugeField (N*2)):
    actualPortGrass432 (Tx N (Fin 3)):=
  ∑ x:Site N,((a:ℂ)^4*f (actualPortPositionPrefix432 a x)) • actualPortTargetWord432 U Z [(x,l)]

theorem actualPortTargetRawSmearPastMem432(a:ℝ)(ha:0<a)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(l:ActualPortFieldLight432)
    (f:ActualPortSpace432→ℂ)(hf:∀x,f x≠0→x 3<0)(U:TargetNativeGaugeField (N*2)):
    actualPortTargetRawSmear432 a Z l f U∈actualPortTargetPastGrass432 N:=by
  let A:=actualPortTargetPastGrass432 N
  unfold actualPortTargetRawSmear432
  apply A.sum_mem
  intro x hx
  by_cases h:f (actualPortPositionPrefix432 a x)=0
  · simp [h,A.zero_mem]
  · have hraw:=hf (actualPortPositionPrefix432 a x) h
    have ht:((x 3).valMinAbs:ℝ)<0:=by
      change a*((x 3).valMinAbs:ℝ)<0 at hraw
      exact neg_of_mul_neg_right hraw ha.le
    have hx':(x 3).valMinAbs<0:=by exact_mod_cast ht
    exact A.smul_mem (actualPortTargetRawPastWordMem432 U Z [(x,l)] (by simp [hx'])) _

theorem actualPortTargetRawSmearPastLinks432(a:ℝ)(ha:0<a)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(l:ActualPortFieldLight432)
    (f:ActualPortSpace432→ℂ)(hf:∀x,f x≠0→x 3<0)(U V:TargetNativeGaugeField (N*2))
    (hUV:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e):
    actualPortTargetRawSmear432 a Z l f U=actualPortTargetRawSmear432 a Z l f V:=by
  unfold actualPortTargetRawSmear432
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h:f (actualPortPositionPrefix432 a x)=0
  · simp [h]
  · have hraw:=hf (actualPortPositionPrefix432 a x) h
    have ht:((x 3).valMinAbs:ℝ)<0:=by
      change a*((x 3).valMinAbs:ℝ)<0 at hraw
      exact neg_of_mul_neg_right hraw ha.le
    have hx':(x 3).valMinAbs<0:=by exact_mod_cast ht
    rw [actualPortTargetRawPastWordLinks432 U V hUV Z [(x,l)] (by simp [hx'])]

theorem actualPortTargetRawSmearTame432(a:ℝ)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)(l:ActualPortFieldLight432)
    (f:ActualPortSpace432→ℂ)(r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ):
    Measurable (fun U:TargetNativeGaugeField (N*2)=>r (actualPortTargetRawSmear432 a Z l f U))∧
      ∃C:ℝ,∀U:TargetNativeGaugeField (N*2),‖r (actualPortTargetRawSmear432 a Z l f U)‖≤C:=by
  classical
  have h:=fun x:Site N=>actualPortTargetRawWordTame432 Z [(x,l)] r
  choose C hC using fun x=> (h x).2
  unfold actualPortTargetRawSmear432
  constructor
  · simp only [map_sum,map_smul,smul_eq_mul]
    exact Finset.measurable_sum _ fun x _=>measurable_const.mul (h x).1
  · refine ⟨∑x:Site N,‖(a:ℂ)^4*f (actualPortPositionPrefix432 a x)‖*C x,?_⟩
    intro U
    simp only [map_sum,map_smul,smul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hC x U) (norm_nonneg _))
end
end Paper
#print axioms Paper.actualPortTargetRawSmearPastMem432
#print axioms Paper.actualPortTargetRawSmearPastLinks432
#print axioms Paper.actualPortTargetRawSmearTame432
