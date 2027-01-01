import Step05ActualNativeLogReadDerivative432

/-! First physical quaternion read of a group product at the
actual identity is additive; exact finite matrix multiplication. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped Matrix ContDiff Topology BigOperators
noncomputable section
local notation "V" => Fin 3→ℝ

theorem actualOldGroupProductEntryDerivative432(f g:ℝ→SU2)(hf0:f 0=1)(hg0:g 0=1)
    (hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0)
    (hg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (g s) i j) 0)(i j:Fin 2):
    HasDerivAt (fun s=>fundamental (f s*g s) i j)
      (deriv (fun s=>fundamental (f s) i j) 0+deriv (fun s=>fundamental (g s) i j) 0) 0:=by
  simp only [fund_mul,Matrix.mul_apply]
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k:Fin 2 => fun _ =>
    (((hf i k).differentiableAt (by simp)).hasDerivAt.mul ((hg k j).differentiableAt (by simp)).hasDerivAt))
  have he:(∑ k:Fin 2,(deriv (fun s=>fundamental (f s) i k) 0 * fundamental (g 0) k j +
      fundamental (f 0) i k * deriv (fun s=>fundamental (g s) k j) 0))=
      deriv (fun s=>fundamental (f s) i j) 0+deriv (fun s=>fundamental (g s) i j) 0:=by
    simp [hf0,hg0,fund_one,Matrix.one_apply,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw [he] at h
  exact h

theorem actualOldQuaternionReadDerivativeProd432(f g:ℝ→SU2)(hf0:f 0=1)(hg0:g 0=1)
    (hf:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (f s) i j) 0)
    (hg:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (g s) i j) 0):
    deriv (fun s=>actualOldQuaternionRead432 (f s*g s)) 0=
      deriv (fun s=>actualOldQuaternionRead432 (f s)) 0+deriv (fun s=>actualOldQuaternionRead432 (g s)) 0:=by
  have hd (u:ℝ→SU2)(hu:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s) i j) 0):
      HasDerivAt (fun s=>actualOldQuaternionRead432 (u s))
        (![ (deriv (fun s=>fundamental (u s) 0 1) 0).im,
           (deriv (fun s=>fundamental (u s) 0 1) 0).re,
           (deriv (fun s=>fundamental (u s) 0 0) 0).im ]:V) 0:=by
    apply hasDerivAt_pi.2
    intro c
    fin_cases c
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((hu 0 1).differentiableAt (by simp)).hasDerivAt
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((hu 0 1).differentiableAt (by simp)).hasDerivAt
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ((hu 0 0).differentiableAt (by simp)).hasDerivAt
  have hp:HasDerivAt (fun s=>actualOldQuaternionRead432 (f s*g s))
      (deriv (fun s=>actualOldQuaternionRead432 (f s)) 0+deriv (fun s=>actualOldQuaternionRead432 (g s)) 0) 0:=by
    rw [(hd f hf).deriv,(hd g hg).deriv]
    apply hasDerivAt_pi.2
    intro c
    fin_cases c
    · simpa [Function.comp_def,actualOldQuaternionRead432] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (actualOldGroupProductEntryDerivative432 f g hf0 hg0 hf hg 0 1)
    · simpa [Function.comp_def,actualOldQuaternionRead432] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (actualOldGroupProductEntryDerivative432 f g hf0 hg0 hf hg 0 1)
    · simpa [Function.comp_def,actualOldQuaternionRead432] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (actualOldGroupProductEntryDerivative432 f g hf0 hg0 hf hg 0 0)
  exact hp.deriv

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldGroupProductEntryDerivative432
#print axioms Step17Source.Occupied.HardTwo.actualOldQuaternionReadDerivativeProd432
