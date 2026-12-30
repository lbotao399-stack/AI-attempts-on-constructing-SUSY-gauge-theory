import PaperStep14CommonFieldCalibration
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences

/-! Actual common finite low-field calibration: a single subsequence
preserves the two inverse transformations. The input bounds follow
from the two true limiting reflected Gram floors, not from finite RP. -/
noncomputable section
open Matrix Metric Set Filter Topology
namespace Paper.Step14FieldMatrixCompact
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem common_inverse_subseq (R S:ℕ→Matrix I I ℂ) (B:ℝ)
    (hR:∀ n i j,‖R n i j‖≤B) (hS:∀ n i j,‖S n i j‖≤B)
    (hRS:∀ n,R n*S n=1) (hSR:∀ n,S n*R n=1) :
    ∃ φ:ℕ→ℕ,StrictMono φ ∧
      ∃ Rlim Slim:Matrix I I ℂ,
        (∀ i j,Tendsto (fun n=>R (φ n) i j) atTop (𝓝 (Rlim i j))) ∧
        (∀ i j,Tendsto (fun n=>S (φ n) i j) atTop (𝓝 (Slim i j))) ∧
        Rlim*Slim=1 ∧ Slim*Rlim=1 := by
  let U:Set (I→I→ℂ):={v|∀ i j,v i j∈closedBall (0:ℂ) B}
  have hu:IsCompact U:=isCompact_pi_infinite (fun i=>isCompact_pi_infinite
    (fun j=>isCompact_closedBall (0:ℂ) B))
  let F : ℕ→(I→I→ℂ)×(I→I→ℂ):=fun n=>(fun i j=>R n i j,fun i j=>S n i j)
  have hm:∀ n,F n∈U×ˢU:=by
    intro n
    exact ⟨fun i j=>by simpa [mem_closedBall,dist_zero_right] using hR n i j,
      fun i j=>by simpa [mem_closedBall,dist_zero_right] using hS n i j⟩
  obtain ⟨v,_,φ,hφ,hv⟩:=(hu.prod hu).tendsto_subseq hm
  have hh:Tendsto (fun n=>F (φ n)) atTop (𝓝 v):=hv
  have hvr:Tendsto (fun n i j=>R (φ n) i j) atTop (𝓝 v.1):=by
    exact (continuous_fst.tendsto v).comp hh
  have hvs:Tendsto (fun n i j=>S (φ n) i j) atTop (𝓝 v.2):=by
    exact (continuous_snd.tendsto v).comp hh
  have hr:∀ i j,Tendsto (fun n=>R (φ n) i j) atTop (𝓝 (v.1 i j)):=
    fun i j=>tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hvr i) j
  have hs:∀ i j,Tendsto (fun n=>S (φ n) i j) atTop (𝓝 (v.2 i j)):=
    fun i j=>tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hvs i) j
  let A : Matrix I I ℂ := Matrix.of v.1
  let Bm : Matrix I I ℂ := Matrix.of v.2
  refine ⟨φ,hφ,A,Bm,hr,hs,?_,?_⟩
  · ext i j
    have h:Tendsto (fun n=>(R (φ n)*S (φ n)) i j) atTop
      (𝓝 ((A*Bm) i j)):=by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ (fun k _=>(hr i k).mul (hs k j))
    have hc:Tendsto (fun n=>(R (φ n)*S (φ n)) i j) atTop
      (𝓝 ((1:Matrix I I ℂ) i j)):=by
      simpa only [hRS] using (tendsto_const_nhds : Tendsto
        (fun _:ℕ=>(1:Matrix I I ℂ) i j) atTop (𝓝 ((1:Matrix I I ℂ) i j)))
    exact tendsto_nhds_unique h hc
  · ext i j
    have h:Tendsto (fun n=>(S (φ n)*R (φ n)) i j) atTop
      (𝓝 ((Bm*A) i j)):=by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ (fun k _=>(hs i k).mul (hr k j))
    have hc:Tendsto (fun n=>(S (φ n)*R (φ n)) i j) atTop
      (𝓝 ((1:Matrix I I ℂ) i j)):=by
      simpa only [hSR] using (tendsto_const_nhds : Tendsto
        (fun _:ℕ=>(1:Matrix I I ℂ) i j) atTop (𝓝 ((1:Matrix I I ℂ) i j)))
    exact tendsto_nhds_unique h hc
end Paper.Step14FieldMatrixCompact
#print axioms Paper.Step14FieldMatrixCompact.common_inverse_subseq
