import Step05ActualNativeQuaternionDerivative432

/-! Exact derivative of the selected compact center equation
at the physical flat samples. The contribution of the center is
the actual ordered sample count. Thus its derivative cancels
the true average sample velocity. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix ContDiff Topology BigOperators
open Filter
noncomputable section
local notation "V" => Fin 3→ℝ

theorem actualOldCompactCenterDerivativeSum432 {D:Type}[Fintype D]
    (u:ℝ→D→SU2)(hu0:∀d,u 0 d=1)
    (hu:∀d i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s d) i j) 0)
    (ψ:ℝ→V)(hψ0:ψ 0=0)(hψ:ContDiffAt ℝ ⊤ ψ 0)
    (hcenter:∀ᶠ s in 𝓝 (0:ℝ),actualOldCompactCenterEquation432 u (s,ψ s)=0):
    (Fintype.card D:ℝ) • deriv ψ 0+∑ d,deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0=0:=by
  let c:=fun s:ℝ=>actualFrameExpGroup (ψ s)
  have hc0:c 0=1:=by rw [show c 0=actualFrameExpGroup (ψ 0) from rfl,hψ0,actualOldFrameExpZero432]
  have hc:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (c s) i j) 0:=fun i j=>
    rawTopGroupExpEntrySmoothAt432 0 ψ hψ i j
  have hprod:∀d i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (c s*u s d) i j) 0:=fun d i j=>
    rawTopGroupProductEntrySmoothAt432 0 c (fun s=>u s d) hc (hu d) i j
  have hprod0:∀d,c 0*u 0 d=1:=fun d=>by simp [hc0,hu0]
  have hlog:∀d,ContDiffAt ℝ ⊤ (fun s=>actualOldCompactLogVector432 (c s*u s d)) 0:=fun d=>
    actualOldCompactLogSmoothAtIdentity432 0 _ (hprod0 d) (hprod d)
  have hvel:∀d,deriv (fun s=>actualOldCompactLogVector432 (c s*u s d)) 0=
      deriv ψ 0+deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0:=by
    intro d
    rw [actualOldCompactLogReadDerivative432 _ (hprod0 d) (hprod d),
      actualOldQuaternionReadDerivativeProd432 c _ hc0 (hu0 d) hc (hu d)]
    exact congrArg (fun z=>z+deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0)
      (actualOldQuaternionReadExpDerivative432 ψ hψ hψ0)
  have he:(fun s:ℝ=>∑d,actualOldCompactLogVector432 (c s*u s d))=ᶠ[𝓝 0](fun _=>0):=hcenter
  have hz:=he.deriv_eq
  rw [deriv_fun_sum (fun d _=>(hlog d).differentiableAt (by simp)),deriv_const] at hz
  simp_rw [hvel] at hz
  rw [Finset.sum_add_distrib,Finset.sum_const] at hz
  simpa [←Nat.cast_smul_eq_nsmul ℝ] using hz

theorem actualOldCompactCenterDerivativeAverage432 {D:Type}[Fintype D][Nonempty D]
    (u:ℝ→D→SU2)(hu0:∀d,u 0 d=1)
    (hu:∀d i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s d) i j) 0)
    (ψ:ℝ→V)(hψ0:ψ 0=0)(hψ:ContDiffAt ℝ ⊤ ψ 0)
    (hcenter:∀ᶠ s in 𝓝 (0:ℝ),actualOldCompactCenterEquation432 u (s,ψ s)=0):
    deriv ψ 0= -(Fintype.card D:ℝ)⁻¹ • ∑d,deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0:=by
  have h:=actualOldCompactCenterDerivativeSum432 u hu0 hu ψ hψ0 hψ hcenter
  have hc:(Fintype.card D:ℝ)≠0:=by simp
  have he:∀i:Fin 3,(Fintype.card D:ℝ)*deriv ψ 0 i+(∑d,deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0) i=0:=by
    intro i
    exact congrFun h i
  ext i
  have hi:=he i
  change deriv ψ 0 i= -(Fintype.card D:ℝ)⁻¹*(∑d,deriv (fun s=>actualOldQuaternionRead432 (u s d)) 0) i
  field_simp
  nlinarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterDerivativeSum432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterDerivativeAverage432
