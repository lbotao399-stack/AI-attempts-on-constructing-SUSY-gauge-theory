import ActualOldNativeRootedLinearMapsRebound432
import ActualOldFramePathMatrixGauge432
import ActualOldDirectReferenceDQCore432
import ActualOldNativeAdjointEntryAbsCore432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}[NeZero N.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
def actualOldNativeAnnularGaugeInputLinear432(g:Site N.val→SU2):
    ActualFrameInput N.val→ₗ[ℝ]ActualFrameInput N.val where
  toFun:=actualOldFrameInputGauge432 g
  map_add' a b:=by
    funext x
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432,mul_add,Finset.sum_add_distrib]
  map_smul' s a:=by
    funext x
    simp only [actualOldFrameInputGauge432,actualOldRootColorRotate432,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [RingHom.id_apply]
    ring

theorem actualOldNativeAnnularGaugeDirectionNorm432(g:Site N.val→SU2)(w:ActualFrameInput N.val):
    ‖actualOldFrameInputGauge432 g w‖≤3*‖w‖:=by
  apply (pi_norm_le_iff_of_nonneg (show 0≤3*‖w‖ by positivity)).2
  intro p
  change |∑c:Fin 3,adjColor (g p.1.1) p.2 c*w (p.1,c)|≤_
  calc
    _≤∑c:Fin 3,|adjColor (g p.1.1) p.2 c*w (p.1,c)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_:Fin 3,‖w‖:=Finset.sum_le_sum (fun c _=>by
      rw [abs_mul]
      have h:|w (p.1,c)|≤‖w‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w (p.1,c)
      exact (mul_le_mul (actualOldNativeAdjointEntryAbs432 (g p.1.1) p.2 c) h (abs_nonneg _) (by norm_num)).trans_eq (one_mul _))
    _=_:=by simp

def actualOldNativeAnnularFlatDirectionMap432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (g:Site N.val→SU2)(c:Fin 3):ActualFrameInput N.val→ₗ[ℝ]ℝ:=
  (actualOldRecordRootedLinearMap432 D).comp
    ((LinearMap.pi fun e:Link N.val=>
      LinearMap.proj (e,c)).comp (actualOldNativeAnnularGaugeInputLinear432 g))
theorem actualOldNativeAnnularFlatDirectionMapApply432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (g:Site N.val→SU2)(c:Fin 3)(w:ActualFrameInput N.val):
    actualOldNativeAnnularFlatDirectionMap432 D g c w=
      actualFirstRecordRootedBondLinear432 D (fun e=>actualOldFrameInputGauge432 g w (e,c)):=by
  unfold actualOldNativeAnnularFlatDirectionMap432
  simp only [LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.proj_apply]
  exact actualOldRecordRootedLinearMapApply432 D _

/-- Exact full physical direction in the same fixed proof gauge is
the finite sum of its true one-hot original columns. The gauge and
flat rooted response are literal linear maps, not evaluated numerical
supports or separately fitted coefficients. -/
theorem actualOldNativeAnnularFlatDirectionSum432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (g:Site N.val→SU2)(c:Fin 3)(w:ActualFrameInput N.val):
    actualFirstRecordRootedBondLinear432 D (fun e=>actualOldFrameInputGauge432 g w (e,c))=
      ∑q:ActualOldDirectCol432 N,w q*actualFirstRecordRootedBondLinear432 D
        (fun e=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (e,c)):=by
  classical
  let F:=actualOldNativeAnnularFlatDirectionMap432 D g c
  have hw:w=∑q:ActualOldDirectCol432 N,w q•actualOldDirectFrameInput432 N q:=by
    funext e
    simp [actualOldDirectFrameInput432,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [←actualOldNativeAnnularFlatDirectionMapApply432]
  change F w=∑q:ActualOldDirectCol432 N,w q*F (actualOldDirectFrameInput432 N q)
  conv_lhs => rw [hw]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul,smul_eq_mul]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAnnularFlatDirectionSum432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeAnnularGaugeDirectionNorm432
