import ActualOldNativeUniformAllColorFlatMatrixRebound432
import ActualOldNativeLocalAdjointNorm432

/-! The exact active color cochain after the same physical local
SU2 gauge is real-linear in the original full selected vector.
Finite inactive zero completion remains unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

def actualOldNativeActiveGaugeColorLinear432(g:Site N.val→SU2)(c:Fin 3):
    (Col→ℝ)→ₗ[ℝ]Cochain N.val where
  toFun v:=actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 g v) c
  map_add' v w:=by
    funext e
    unfold actualOldNativeActiveColorCochain432 actualOldLocalGaugeRotateVector432
    by_cases h:(e,c)∈(Win).active
    · simp [h,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · simp [h]
  map_smul' t v:=by
    funext e
    unfold actualOldNativeActiveColorCochain432 actualOldLocalGaugeRotateVector432
    by_cases h:(e,c)∈(Win).active
    · simp only [h,if_pos,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    · simp [h]

theorem actualOldNativeActiveGaugeColorLinearApply432(g:Site N.val→SU2)(c:Fin 3)(v:Col→ℝ):
    actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c v=
      actualOldNativeActiveColorCochain432 N M L sites r tree (actualOldLocalGaugeRotateVector432 g v) c:=rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveGaugeColorLinearApply432
