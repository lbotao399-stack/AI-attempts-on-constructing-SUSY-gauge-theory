import SelectedSector.CommonMotion
import XuGap.ActualCommonGraphCutCharges

/-! Trivial grading on a central part implies vanishing of
every physical supercharge there, hence zero energy by the trace
identity and spectral right continuity. The converse uses locality. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

theorem killed_ground (v : S.resolution.smooth)
    (hE : EnergyCut (F.susy.P 0) S.cut)
    (hq : ∀ i, F.susy.Q i v = 0) (hb : ∀ i, F.susy.bar i v = 0) : S.cut 0 v = v := by
  have h0 : F.susy.P 0 v = 0 := by
    have ht := congrArg (fun A : Module.End ℂ S.resolution.smooth => A v) F.susy.trace.symm
    simp only [LinearMap.smul_apply,Fin.sum_univ_two,LinearMap.add_apply,Module.End.mul_apply,
      hq,hb,map_zero,zero_add,smul_eq_zero] at ht
    exact ht.resolve_left (by norm_num)
  apply hE.right 0 le_rfl
  intro e he
  have ht := hE.high e he.le v
  rw [h0,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at ht
  by_contra hn
  exact (not_lt_of_ge ht) (mul_pos he (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))))

variable (C : Common S F Λ) (A : Set Λ) (hA : MeasurableSet A)

include hA in
theorem Common.grade_ground (B : ActualOperators8Labels F) :
    C.p A * F.grade.sign = C.p A ↔ S.cut 0 * C.p A = C.p A := by
  have hG := C.central_grade A hA
  constructor
  · intro hg
    have he (x : H) : F.grade.sign (C.p A x) = C.p A x :=
      congrArg (fun M : H →L[ℂ] H => M x) (hG.eq.symm.trans hg)
    apply C.on_words
    intro j
    let u := F.word (words F (C.r j))
    let v : S.resolution.smooth := ⟨C.p A u,actualCommonGraph_smooth F C.total C.ground
      (actualCommonGraph_atomCovariant C.move) _ (C.P.graph A hA) u⟩
    have hv : F.grade.core v = v := Subtype.ext (he u)
    have hk (Q : Module.End ℂ S.resolution.smooth) (h : Q * F.grade.core = -(F.grade.core * Q))
        (hh : C.p A (Q u) = (Q v : H)) : Q v = 0 := by
      have hh' : F.grade.core (Q v) = Q v := by
        apply Subtype.ext
        change F.grade.sign (Q v) = (Q v : H)
        rw [←hh,he]
      have ht := congrArg (fun M : Module.End ℂ S.resolution.smooth => M v) h
      simp only [Module.End.mul_apply,hv,LinearMap.neg_apply,hh'] at ht
      rw [eq_neg_iff_add_eq_zero,←two_smul ℂ,smul_eq_zero] at ht
      exact ht.resolve_left two_ne_zero
    have hm (i) := actualCommonGraph_supercharges C.total C.ground C.move _ (C.P.graph A hA)
      C.generator.cutoff i u (actualLocalChargeAction_Q B i) (actualLocalChargeAction_bar B i)
    exact killed_ground v C.generator.cutoff (fun i => hk _ (F.oddQ i) (hm i).1)
      (fun i => hk _ (F.oddBar i) (hm i).2)
  intro hs
  rw [hG.eq]
  apply ContinuousLinearMap.ext
  intro x
  exact actualCommonGround_even (F:=F) C.total C.ground
    (actualSectorsReadComm S F.grade.sign C.grade (energySymbol_bounded 0))
    (actualGroundCorner_exactOdd F C.move) (C.p A x)
    (congrArg (fun M : H →L[ℂ] H => M x) hs)

#print axioms XuGap.SelectedSector.killed_ground
#print axioms XuGap.SelectedSector.Common.grade_ground
end XuGap.SelectedSector
