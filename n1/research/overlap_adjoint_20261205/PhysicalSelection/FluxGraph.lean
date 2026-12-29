import XuGap.OriginalU11ActualOperators8Heat851
import PhysicalSelection.GroundSquare

/-! Only the primary Q rows at the origin are used. Approximate both legs
simultaneously in the original word graph at fixed positive heat times. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000
variable {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup U] [Module ℂ U] {J : JointSpectrum H}
    (K : OriginalU11RawFlux851 (V := U) J)
local notation "D" => J.resolution.smooth

omit [CompleteSpace H] in
theorem flux_approx {W : Submodule ℂ D} {u : ℕ → W} {v : D}
    (h : OriginalU11WordApprox851 J u v) {A : Module.End ℂ D} (ha : ActualSeminormRegular J A) :
    Tendsto (fun n => (A (u n).val : H)) atTop (𝓝 (A v : H)) := by
  obtain ⟨k,C,hC,hb⟩ := ha 2
  exact originalGraphApprox_map851 J ha hC hb (h k)

omit [CompleteSpace H] in
theorem flux_identity {W : Submodule ℂ D} {u : ℕ → W} {v : D}
    (h : OriginalU11WordApprox851 J u v) :
    Tendsto (fun n => ((u n).val : H)) atTop (𝓝 (v:H)) :=
  flux_approx h (ActualSeminormRegular.one J)

theorem flux_matrix (M N : H →L[ℂ] H) (i : Fin 2) (p : Bool)
    (h : ∀ (u v : U),
      (if p then ⟪(K.read (K.bar i u):H),M (K.read v)⟫_ℂ + ⟪(K.read u:H),M (K.read (K.q i v))⟫_ℂ
      else ⟪(K.read (K.bar i u):H),M (K.read v)⟫_ℂ - ⟪(K.read u:H),M (K.read (K.q i v))⟫_ℂ) =
        ⟪(K.read u:H),N (K.read v)⟫_ℂ) (x y : D) :
    (if p then ⟪(originalRawBar851 J K i x:H),M y⟫_ℂ + ⟪(x:H),M (originalRawQ851 J K i y)⟫_ℂ
      else ⟪(originalRawBar851 J K i x:H),M y⟫_ℂ - ⟪(x:H),M (originalRawQ851 J K i y)⟫_ℂ) =
        ⟪(x:H),N y⟫_ℂ := by
  obtain ⟨u,hu⟩ := originalU11JointApprox851 J K.graphDense x
  obtain ⟨v,hv⟩ := originalU11JointApprox851 J K.graphDense y
  have fa := flux_identity hu
  have fb := flux_identity hv
  have ga : Tendsto (fun n => (originalRawBar851 J K i (u n).val:H)) atTop
      (𝓝 (originalRawBar851 J K i x:H)) := flux_approx hu ((K.wordFlux J).bReg i)
  have gb : Tendsto (fun n => (originalRawQ851 J K i (v n).val:H)) atTop
      (𝓝 (originalRawQ851 J K i y:H)) := flux_approx hv ((K.wordFlux J).qReg i)
  have l := ga.inner (𝕜 := ℂ) ((M.continuous.tendsto _).comp fb)
  have r := fa.inner (𝕜 := ℂ) ((M.continuous.tendsto _).comp gb)
  have s := fa.inner (𝕜 := ℂ) ((N.continuous.tendsto _).comp fb)
  cases p
  · refine tendsto_nhds_unique_of_eventuallyEq (l.sub r) s (Eventually.of_forall fun n => ?_)
    obtain ⟨a,ha⟩ := (u n).property
    obtain ⟨b,hb⟩ := (v n).property
    simp only [Function.comp_apply,← ha,← hb,originalRawBar_read851,originalRawQ_read851]
    exact h a b
  · refine tendsto_nhds_unique_of_eventuallyEq (l.add r) s (Eventually.of_forall fun n => ?_)
    obtain ⟨a,ha⟩ := (u n).property
    obtain ⟨b,hb⟩ := (v n).property
    simp only [Function.comp_apply,← ha,← hb,originalRawBar_read851,originalRawQ_read851]
    exact h a b

#print axioms XuGap.NativeSchwartz.flux_approx
#print axioms XuGap.NativeSchwartz.flux_identity
#print axioms XuGap.NativeSchwartz.flux_matrix
end XuGap.NativeSchwartz
