import ChargeLimit.OperatorBarrel
import ChargeLimit.ChamberFatou
import ChargeLimit.MovingForms

/-! A weakly integrable family of scalar distributions defines a
continuous map into L¹. The sublevels of the pullback norm are
closed by Fatou, so barrelledness gives continuity without prescribing
a common Schwartz seminorm for all the individual distributions. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S}

def expectation (P : Measure S) : Lp ℂ 1 P →L[ℂ] ℂ where
  toFun g := ∫ s, g s ∂P
  map_add' f g := by
    rw [integral_congr_ae (Lp.coeFn_add f g)]
    exact integral_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  map_smul' z f := by
    rw [integral_congr_ae (Lp.coeFn_smul z f)]
    exact integral_smul z _
  cont := continuous_integral

lemma expectation_value {f : S → ℂ} (hf : Integrable f P) :
    expectation P (hf.toL1 f) = ∫ s, f s ∂P :=
  integral_congr_ae hf.coeFn_toL1

variable {a : S → Test → ℂ} (ha : ∀ᵐ s ∂P, IsForm (a s))
  (hi : ∀ f, Integrable (fun s => a s f) P)
include ha hi

theorem vector_form : VectorForm (fun f => (hi f).toL1 _) := by
  let A : Test →ₗ[ℂ] Lp ℂ 1 P := {
    toFun := fun f => (hi f).toL1 _
    map_add' := fun f g => by
      apply Lp.ext
      refine (hi _).coeFn_toL1.trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      filter_upwards [ha,(hi f).coeFn_toL1,(hi g).coeFn_toL1] with s hs hf hg
      obtain ⟨F,hF⟩ := hs
      simp only [Pi.add_apply,hf,hg,← hF,map_add]
    map_smul' := fun z f => by
      apply Lp.ext
      refine (hi _).coeFn_toL1.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul z _).symm)
      filter_upwards [ha,(hi f).coeFn_toL1] with s hs hf
      obtain ⟨F,hF⟩ := hs
      simp only [Pi.smul_apply,hf,← hF,map_smul]
  }
  letI := XuGap.NativeSchwartz.test_barrelled X
  let q := (normSeminorm ℂ (Lp ℂ 1 P)).comp A
  have hq (f : Test) : q f = ∫ s, ‖a s f‖ ∂P := L1.norm_of_fun_eq_integral_norm (hi f)
  have hl : LowerSemicontinuous q := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro r
    apply IsSeqClosed.isClosed
    intro u v hu hv
    change q v ≤ r
    rw [hq]
    refine (fatou_cost (a:=fun i s => a s (u i)) (fun i => hi _)
      (tendsto_const_nhds (x:=r)) (fun i => (hq _).symm.trans_le (hu i)) ?_).2
    exact ha.mono fun _ h => (h.continuous.tendsto _).comp hv
  exact ⟨⟨A,Vacua.continuous_of_norm_test A (q.continuous_of_lowerSemicontinuous hl)⟩,rfl⟩

theorem integral_form : IsForm fun f => ∫ s, a s f ∂P := by
  obtain ⟨L,hL⟩ := vector_form ha hi
  refine ⟨(expectation P).comp L,?_⟩
  funext f
  rw [ContinuousLinearMap.comp_apply,hL]
  exact expectation_value _

end ChargeLimit.Ordered
