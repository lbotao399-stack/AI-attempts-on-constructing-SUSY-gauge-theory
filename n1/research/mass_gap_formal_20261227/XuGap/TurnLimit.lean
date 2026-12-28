import XuGap.ForwardLimit
import XuGap.PairScalar

/-!
# Passing physical covariance to a limit of boosted polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable [CompleteSpace H] {U V : CoreField S.resolution.smooth} {K C : ℝ}
     {m : ℕ} (hk : 0 ≤ K) (h : EnergyLipschitz (A.momentum g⁻¹) K) (hb : K*c ≤ b)

omit [CompleteSpace H] in
theorem CoherentSlice.site (k : CoherentSlice S e D) (x : Spatial) :
    CoherentSlice S e (S.atSite e x D) := by
  intro b c hp hc
  rw [JointSpectrum.atSite,JointSpectrum.atSite,← S.transport_cut,k hp hc]

theorem LorentzAction.polynomial_inner (A : LorentzAction S L) (g : L)
    (U : CoreField S.resolution.smooth)
    (hu : FiniteLeg S e b u) (hv : FiniteLeg S e b v)
    (wu : FiniteLeg S e c ((A.motion g).W u)) (wv : FiniteLeg S e c ((A.motion g).W v)) :
    ⟪(A.motion g).W u,((A.symmetry g).map U).corner e c ((A.motion g).W v)⟫_ℂ =
    ⟪u,U.corner e b v⟫_ℂ := by
  let T := A.symmetry g
  have hw (x : H) (hx : FiniteLeg S e b x) (wx : FiniteLeg S e c ((A.motion g).W x)) :
      (S.input (c*e)).includeBand ((A.motion g).W x) =
        T.V ((S.input (b*e)).includeBand x) := by
    apply Subtype.ext
    change S.cut (c*e) _ = (A.motion g).W (S.cut (b*e) x)
    rw [show S.cut (b*e) x = x from hx]
    exact wx
  rw [CoreField.corner_value,CoreField.corner_value,hw u hu wu,hw v hv wv]
  let i := (S.input (b*e)).includeBand
  change ⟪(T.V (i u) : H),(T.V.conj U.act (T.V (i v)) : H)⟫_ℂ = _
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,T.agree,T.agree,T.U.inner_map_map]

theorem SliceTurn.of_limit (U : ℕ → CoreField S.resolution.smooth)
    (hs : ∀ b : ℝ, 0 < b → Tendsto (fun n => (U n).corner e b) atTop (𝓝 (D b)))
    (ht : ∀ c : ℝ, 0 < c → Tendsto (fun n => ((A.symmetry g).map (U n)).corner e c)
      atTop (𝓝 ((z⁻¹ • Y) c))) (hz : z ≠ 0) : SliceTurn A g e z D Y := by
  intro b c u v hb hc hu hv wu wv
  have hm (x y : H) : Continuous (fun X : H →L[ℂ] H => ⟪x,X y⟫_ℂ) :=
    continuous_const.inner (𝕜 := ℂ) (continuous_id.clm_apply continuous_const)
  have h₁ := ((hm u v).tendsto _).comp (hs b hb)
  have h₂ := ((hm ((A.motion g).W u) ((A.motion g).W v)).tendsto _).comp (ht c hc)
  have hp := tendsto_nhds_unique (h₂.congr' (Eventually.of_forall
    (fun n => A.polynomial_inner g (U n) hu hv wu wv))) h₁
  rw [Pi.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right] at hp
  rw [← hp,mul_inv_cancel_left₀ hz]

#print axioms XuGap.CoherentSlice.site
#print axioms XuGap.LorentzAction.polynomial_inner
#print axioms XuGap.SliceTurn.of_limit

end XuGap
