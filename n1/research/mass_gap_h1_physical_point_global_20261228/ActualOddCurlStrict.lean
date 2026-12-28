import XuGap.ActualOddShellStrictReal
import XuGap.ConeStrict
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ→H→L[ℂ] H} {Ω:H} {S:ℝ} {T:ShellTranslations P Ω}
    {F:HookFrame V} {X:V→ₗ[ℂ] ℝ→H→L[ℂ] H} {A:CompressedSpinor H}
    {Q:Fin 2→ℝ→H→L[ℂ] H} {c:ℂ}
omit [CompleteSpace H] in
theorem HookOrbit.odd_curl_estimate (h:HookOrbit F T X A Q c) (χ:CompactTransfer) (z:WeylPair)
    (ha:ShellEstimate P Ω S (9/2) (3/2) (lowShell (T.curl A χ (spinUnit 0) (spinUnit 1) z))) :
    ShellEstimate P Ω S (9/2) (3/2) (lowShell (T.read χ.test (X (F.currentCurl z)))) := by
  have a:=ha.const_smul c⁻¹
  rw [← map_smul] at a
  apply lowShell_congr a
  intro E he hu s hs _
  have e:E≤1:=by linarith
  simp only [Pi.smul_apply,h.curl_test χ he e hs z,inv_smul_smul₀ h.factor]

variable {τ:Type} {D:Submodule ℂ H} {G:Superalgebra D} {M:PointMultiplet G V τ}
 {P B:ℝ→H→L[ℂ] H} {o:D} {T:ShellTranslations P (o:H)} {r:EnergyCut (G.P 0) B}
 {X:V→ₗ[ℂ] ℝ→H→L[ℂ] H} {A A':CompressedSpinor H} {v:ℂ} {S:ℝ}
 {O W:Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
 (m:TensorMotion O W M r o T X A A' S v)
 (χ:CompactTransfer) (hc:0∉tsupport χ.f)
include m hc in
theorem TensorMotion.odd_first_bound (z:WeylPair) :
    ShellEstimate P o S (9/2) (3/2) (lowShell (T.read χ.test (X (M.rightHook.currentCurl z)))) :=
  m.first.odd_curl_estimate χ z
    (CircleData.curl m.nonzero m.rightBand m.rightData χ hc (spinUnit 0) (spinUnit 1) z
      (fun _ he=>m.joint.contract he))
include m hc in
theorem TensorMotion.odd_other_bound (z:WeylPair) :
    ShellEstimate P o S (9/2) (3/2) (lowShell (T.read χ.test (X (M.leftHook.currentCurl z)))) := by
  rw [← T.reflect_read χ]
  have k:conj v≠0:=by simpa using m.nonzero
  exact m.other.odd_curl_estimate χ.reflect z
    (CircleData.curl k m.leftBand m.leftData χ.reflect (CompactTransfer.reflect_away hc)
       (spinUnit 0) (spinUnit 1) z (fun _ he=>m.joint.contract he))

omit [CompleteSpace H] in
theorem PointMultiplet.currentCurl_submodule (M:PointMultiplet G V τ)
    (Z:Submodule ℂ V) (h:∀ v i j,M.deriv i j v∈Z) (z:WeylPair) :
    M.rightHook.currentCurl z∈Z ∧ M.leftHook.currentCurl z∈Z := by
  constructor
  · unfold HookFrame.currentCurl
    apply Z.sub_mem
    all_goals
      simp only [HookFrame.p,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
      exact Z.add_mem (Z.smul_mem _ (h _ _ _)) (Z.smul_mem _ (h _ _ _))
  · unfold HookFrame.currentCurl
    apply Z.sub_mem
    all_goals
      simp only [HookFrame.p,PointMultiplet.leftHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
      exact Z.add_mem (Z.smul_mem _ (h _ _ _)) (Z.smul_mem _ (h _ _ _))

variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ:Measure Momentum} [SigmaFinite μ] {L:Momentum→V→ₗ[ℂ] Y}
    {R:Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a:SpectralOrbit R μ (axialWeight (fun k=>M.axialForm (L k)))}
    (b:SpinCover a) (η:Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (resol:VacuumResolution M m.joint o X μ L)
    (d:∀ E,0<E→E≤1/8→Nonempty (BandActions M r X E))

include m b η resol d in
theorem TensorMotion.odd_strict_vacuum (hs:1≤S) (z:WeylPair)
    (u:OuterBands T (X (M.rightHook.currentCurl z)))
    (u':OuterBands T (X (M.leftHook.currentCurl z))) :
    ∃ C:ℝ,0≤C ∧
       (∀ E:ℝ,0<E→E≤1/8→‖X (M.rightHook.currentCurl z) E‖≤C*E^((9:ℝ)/2) ∧
           ‖X (M.leftHook.currentCurl z) E‖≤C*E^((9:ℝ)/2)) ∧
       Tendsto (fun E=>‖X (M.rightHook.currentCurl z) E o‖/E^((9:ℝ)/2)) (𝓝[>] 0) (𝓝 0) ∧
       Tendsto (fun E=>‖X (M.leftHook.currentCurl z) E o‖/E^((9:ℝ)/2)) (𝓝[>] 0) (𝓝 0) := by
  have tail (E:ℝ) (he:0<E) (hu:E≤1/8) :=
    M.currentCurl_submodule (vanishingReads T X E) (m.first.vanishing he (by linarith)) z
  obtain ⟨C,hC,hB⟩ := (m.odd_first_bound centerRing centerRing_zero z).bound
  obtain ⟨K,hK,hD⟩ := (m.odd_other_bound centerRing centerRing_zero z).bound
  have b1 (E:ℝ) (he:0<E) (hu:E≤1/8) (s:ℝ) (ht:0<s) (ht':s≤1) :
      ‖T.read centerRing.test (X (M.rightHook.currentCurl z)) E s‖≤C*E^((9:ℝ)/2)*s^((3:ℝ)/2) := by
    have a:=hB E he (by linarith) s ht (ht'.trans hs)
    rwa [lowShell_apply,if_pos hu] at a
  have b2 (E:ℝ) (he:0<E) (hu:E≤1/8) (s:ℝ) (ht:0<s) (ht':s≤1) :
      ‖T.read centerRing.test (X (M.leftHook.currentCurl z)) E s‖≤K*E^((9:ℝ)/2)*s^((3:ℝ)/2) := by
    have a:=hD E he (by linarith) s ht (ht'.trans hs)
    rwa [lowShell_apply,if_pos hu] at a
  have b3 (s:ℝ) (ht:0<s) (ht':s≤1) :
      Tendsto (fun E=>‖P E (T.read centerRing.test (X (M.rightHook.currentCurl z)) E s o)‖/E^((9:ℝ)/2))
        (𝓝[>] 0) (𝓝 0) := by
    refine ((m.odd_first_bound centerRing centerRing_zero z).strict s ht (ht'.trans hs)).congr' ?_
    filter_upwards [low_energy] with E he
    rw [lowShell_apply,if_pos he.2]
  have b4 (s:ℝ) (ht:0<s) (ht':s≤1) :
      Tendsto (fun E=>‖P E (T.read centerRing.test (X (M.leftHook.currentCurl z)) E s o)‖/E^((9:ℝ)/2))
        (𝓝[>] 0) (𝓝 0) := by
    refine ((m.odd_other_bound centerRing centerRing_zero z).strict s ht (ht'.trans hs)).congr' ?_
    filter_upwards [low_energy] with E he
    rw [lowShell_apply,if_pos he.2]
  let a:ℝ:=9/2
  have t1 := u.strict_real a (fun E he hu=>(tail E he hu).1) hC b1
      (fun _ he=>m.joint.contract he) b3
  have t2 := u'.strict_real a (fun E he hu=>(tail E he hu).2) hK b2
      (fun _ he=>m.joint.contract he) b4
  refine ⟨8/7*(C+K),by positivity,fun E he hu=>?_,?_,?_⟩
  · exact ⟨(u.bound_real a (fun E he hu=>(tail E he hu).1) hC b1 he hu).trans (by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg he.le _);linarith),
      (u'.bound_real a (fun E he hu=>(tail E he hu).2) hK b2 he hu).trans (by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg he.le _);linarith)⟩
  · refine t1.congr' ?_
    filter_upwards [low_energy] with E he
    obtain ⟨dd⟩:=d E he.1 he.2
    have hh := (b.current_fixed η resol m.vacuum he.1 (by linarith [he.2]) dd z).1
    have hfix : P E (X (M.rightHook.currentCurl z) E o)=X (M.rightHook.currentCurl z) E o :=
      (sub_eq_zero.mp hh).symm
    rw [hfix]
  · refine t2.congr' ?_
    filter_upwards [low_energy] with E he
    obtain ⟨dd⟩:=d E he.1 he.2
    have hh := (b.current_fixed η resol m.vacuum he.1 (by linarith [he.2]) dd z).2
    have hfix : P E (X (M.leftHook.currentCurl z) E o)=X (M.leftHook.currentCurl z) E o :=
      (sub_eq_zero.mp hh).symm
    rw [hfix]

#print axioms XuGap.HookOrbit.odd_curl_estimate
#print axioms XuGap.TensorMotion.odd_first_bound
#print axioms XuGap.TensorMotion.odd_other_bound
#print axioms XuGap.PointMultiplet.currentCurl_submodule
#print axioms XuGap.TensorMotion.odd_strict_vacuum
end XuGap
