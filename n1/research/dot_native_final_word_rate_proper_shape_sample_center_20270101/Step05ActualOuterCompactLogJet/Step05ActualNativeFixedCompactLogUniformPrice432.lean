import Step05ActualNativeFixedCompactLogReadback432
import Step05ActualNativeFixedOuterUniformPrice432
import Step05ActualNativeBasedBankUniformJet432

/-! Fixed actual compact logarithm is one chart on fundamental matrices.
Its positive degree jets pay a single constant chosen before period and
physical group family. The branch at zero is the actual angle/sinc log,
not a new logarithm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
local notation "C" => Fin 3→ℝ

def rawTopNativeQuaternionReadMatrixCLM432:Mat2→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun Q=>![(Q 0 1).im,(Q 0 1).re,(Q 0 0).im]
    map_add':=by intro A B;funext c;fin_cases c <;> simp
    map_smul':=by intro r A;funext c;fin_cases c <;> simp }

theorem rawTopNativeQuaternionReadMatrixOne432:
    rawTopNativeQuaternionReadMatrixCLM432 (1:Mat2)=0:=by
  funext c
  fin_cases c <;> simp [rawTopNativeQuaternionReadMatrixCLM432]

theorem rawTopNativeFixedCompactLogUniformPrice432:
    ∃B:ℝ,1≤B∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],
      ∀(u:E→SU2)(x:E),u x=1→ContDiffAt ℝ ⊤ (fun a=>fundamental (u a)) x→
      ∀D:ℝ,1 ≤ D → (∀ k : ℕ, 1 ≤ k → k ≤ 4 → 
        ‖iteratedFDeriv ℝ k (fun a=>fundamental (u a)) x‖≤D^k)→
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 → 
      ‖iteratedFDeriv ℝ k (fun a=>actualOldCompactLogVector432 (u a)) x‖≤(B*D)^k:=by
  obtain ⟨χ,hχ,hχ0,hInv⟩:=actualOldCompactLogLocalInverse432
  let F:=χ∘rawTopNativeQuaternionReadMatrixCLM432
  have hf:ContDiffAt ℝ ⊤ F 1:=by
    apply ContDiffAt.comp
    · rw [rawTopNativeQuaternionReadMatrixOne432];exact hχ
    · exact rawTopNativeQuaternionReadMatrixCLM432.contDiff.contDiffAt
  obtain ⟨B,hB,hPrice⟩:=rawTopNativeFixedOuterUniformPrice432 F 1 hf
  refine ⟨B,hB,?_⟩
  intro E _ _ u x h0 hu D hD hJet k hk hk4
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a) i j) x:=by
    intro i j
    exact (rawTopNativeMat2EntryCLM432 i j).contDiff.contDiffAt.comp _ hu
  have he:=rawTopNativeFixedCompactLogReadback432 χ hInv x u h0 hQ
  have he':(fun a=>actualOldCompactLogVector432 (u a))=ᶠ[𝓝 x]
      (F∘(fun a=>fundamental (u a))):=he
  have hEq:iteratedFDeriv ℝ k (fun a=>actualOldCompactLogVector432 (u a)) x=
      iteratedFDeriv ℝ k (F∘(fun a=>fundamental (u a))) x:=
    (he'.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds
  rw [hEq]
  apply hPrice E _ x
  · simp [h0,fund_one]
  · exact hu
  · exact hD
  · exact hJet
  · exact hk
  · exact hk4

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeQuaternionReadMatrixOne432
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedCompactLogUniformPrice432
