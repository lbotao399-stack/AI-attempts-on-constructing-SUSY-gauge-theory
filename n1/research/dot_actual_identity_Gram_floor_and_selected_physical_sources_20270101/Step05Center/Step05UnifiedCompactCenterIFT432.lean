import Step05UnifiedCompactLogExpLocal432
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual finite ordered compact logarithmic center has a local
smooth root near the identity, from the exact sample family and
the literal left product. At the flat input the derivative is
the actual finite sample count times identity, not a fitted H. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open Filter
open scoped ContDiff Topology Matrix BigOperators
noncomputable section
local notation "V" => Fin 3 → ℝ
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
variable {D:Type}[Fintype D][Nonempty D]

def actualOldCompactCenterEquation432 (u:A→D→SU2)(p:A×V):V:=
  ∑ d,actualOldCompactLogVector432 (actualFrameExpGroup p.2 * u p.1 d)

theorem actualOldCompactCenterEquationSmooth432 (u:A→D→SU2)(x:A)
    (h0:∀d,u x d=1)(hQ:∀d i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a d) i j) x):
    ContDiffAt ℝ ⊤ (actualOldCompactCenterEquation432 u) (x,0):=by
  unfold actualOldCompactCenterEquation432
  apply ContDiffAt.sum
  intro d _
  apply actualOldCompactLogSmoothAtIdentity432
  · simp [h0,actualOldFrameExpZero432]
  · intro i j
    rw [show (fun p:A×V=>fundamental (actualFrameExpGroup p.2 * u p.1 d) i j)=
      (fun p:A×V=>∑ k:Fin 2,fundamental (actualFrameExpGroup p.2) i k * fundamental (u p.1 d) k j) from by
        funext p;rw [fund_mul,Matrix.mul_apply]]
    apply ContDiffAt.sum
    intro k _
    apply ContDiffAt.mul
    · change ContDiffAt ℝ ⊤ ((fun v:V=>fundamental (actualFrameExpGroup v) i k) ∘ Prod.snd) (x,0)
      have h:ContDiff ℝ ⊤ (fun v:V=>fundamental (actualFrameExpGroup v) i k):=by
        simp only [actualFrameExpGroupMatrix];exact actualFrameExpEntrySmooth432 i k
      exact h.contDiffAt.comp _ contDiffAt_snd
    · change ContDiffAt ℝ ⊤ ((fun a:A=>fundamental (u a d) k j) ∘ Prod.fst) (x,0)
      exact (hQ d k j).comp _ contDiffAt_fst

theorem actualOldCompactCenterFlatDeriv432 (u:A→D→SU2)(x:A)
    (h0:∀d,u x d=1):
    HasFDerivAt (fun v:V=>actualOldCompactCenterEquation432 u (x,v))
      ((Fintype.card D:ℝ) • ContinuousLinearMap.id ℝ V) 0:=by
  have h:HasFDerivAt (fun v:V=>(Fintype.card D:ℝ)•v)
      ((Fintype.card D:ℝ) • ContinuousLinearMap.id ℝ V) 0:=
    by
    have hI:HasFDerivAt (fun v:V=>v) (ContinuousLinearMap.id ℝ V) 0:=hasFDerivAt_id _
    exact hI.const_smul (Fintype.card D:ℝ)
  apply h.congr_of_eventuallyEq
  filter_upwards [actualOldCompactLogExpLocal432] with v hv
  simp [actualOldCompactCenterEquation432,h0,hv,nsmul_eq_mul]
  rfl

theorem actualOldCompactCenterIFT432 (u:A→D→SU2)(x:A)
    (h0:∀d,u x d=1)(hQ:∀d i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a d) i j) x):
    ∃ψ:A→V,ψ x=0∧ContDiffAt ℝ ⊤ ψ x∧
      (∀ᶠ a in 𝓝 x,actualOldCompactCenterEquation432 u (a,ψ a)=0)∧
      (∀φ:A→V,φ x=0→ContinuousAt φ x→
        (∀ᶠ a in 𝓝 x,actualOldCompactCenterEquation432 u (a,φ a)=0)→φ=ᶠ[𝓝 x]ψ)∧
      (∀ᶠ p in 𝓝 (x,0),actualOldCompactCenterEquation432 u p=0↔ψ p.1=p.2):=by
  let F:=actualOldCompactCenterEquation432 u
  have hF:ContDiffAt ℝ ⊤ F (x,0):=actualOldCompactCenterEquationSmooth432 u x h0 hQ
  let R:V→L[ℝ]A×V:=ContinuousLinearMap.inr ℝ A V
  let H:=fderiv ℝ F (x,0) ∘L R
  have hd:HasFDerivAt F (fderiv ℝ F (x,0)) (x,0):=(hF.differentiableAt (by simp)).hasFDerivAt
  have hcomp:HasFDerivAt (fun v:V=>F (x,v)) H 0:=by
    have hR:HasFDerivAt (fun v:V=>(x,v)) R 0:=by
      have hh:HasFDerivAt (fun v:V=>(x,v)) ((0:V→L[ℝ]A).prod (ContinuousLinearMap.id ℝ V)) 0:=
        (hasFDerivAt_const x (0:V)).prodMk (hasFDerivAt_id (0:V))
      exact hh
    exact hd.comp 0 hR
  have hh:H=(Fintype.card D:ℝ) • ContinuousLinearMap.id ℝ V:=by
    rw [←hcomp.fderiv,(actualOldCompactCenterFlatDeriv432 u x h0).fderiv]
  let c:ℝ:=Fintype.card D
  have hc:c≠0:=by simp [c]
  let J:V→L[ℝ]V:=c⁻¹ • ContinuousLinearMap.id ℝ V
  have hleft:H ∘L J=ContinuousLinearMap.id ℝ V:=by
    ext v i
    change H (c⁻¹ • v) i=v i
    rw [hh]
    change c*(c⁻¹*v i)=v i
    field_simp
  have hright:J ∘L H=ContinuousLinearMap.id ℝ V:=by
    ext v i
    change c⁻¹*(H v i)=v i
    rw [hh]
    change c⁻¹*(c*v i)=v i
    field_simp
  have hi:H.IsInvertible:=ContinuousLinearMap.IsInvertible.of_inverse hleft hright
  have hzero:F (x,0)=0:=by
    have hlog0:actualOldCompactLogVector432 1=0:=by ext c;simp [actualOldCompactLogVector432,angle,fund_one]
    simp [F,actualOldCompactCenterEquation432,h0,actualOldFrameExpZero432,hlog0]
  let ψ:=hF.implicitFunction (by simp) hi
  refine ⟨ψ,hF.implicitFunction_apply_self (by simp) hi,hF.contDiffAt_implicitFunction (by simp) hi,?_,?_,?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction (by simp) hi] with a ha
    rwa [hzero] at ha
  · intro φ hφ0 hφ hstat
    have ht:Tendsto (fun a:A=>(a,φ a)) (𝓝 x) (𝓝 (x,0)):=by
      simpa [hφ0] using (continuousAt_id.prodMk hφ).tendsto
    have hu:=hF.eventually_apply_eq_iff_implicitFunction (by simp) hi
    filter_upwards [ht.eventually hu,hstat] with a ha hb
    exact (ha.mp (by simpa [hzero,F] using hb)).symm
  · simpa [F,hzero] using hF.eventually_apply_eq_iff_implicitFunction (by simp) hi
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterEquationSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterFlatDeriv432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterIFT432
