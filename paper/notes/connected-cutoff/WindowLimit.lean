import WindowCompact
import WindowPrice
import CommonSubsequence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # One common subsequence for all strictly ordered bilinear tests -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 14000
set_option maxRecDepth 6000
namespace Paper.Occupied
open MeasureTheory Filter TopologicalSpace
open scoped Topology SchwartzMap
noncomputable section
variable {ι : Type} [Countable ι]
variable (N : ι → ℕ → ℕ+) (a β : ι → ℕ → ℝ)
    (c : ι → ℕ → SU2 → ℝ) (Z : ι → ℕ → Matrix Field Field ℂ)

theorem window_subsequence
    (hb : ∀ p j r (u : Fin j → Bool), ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ x ∈ chiralWindow (N p n) (a p n) j r,
        ‖chiralSample (N p n) (a p n) (β p n) (c p n) (Z p n) u x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ p j (u : Fin j → Bool) (f : 𝓢(Fin j → Space,ℂ)), TimeOrdered f →
        ∃ z : ℂ, Tendsto (fun k => latticeCorrelation (N:=N p (φ k))
          (a p (φ k)) (β p (φ k)) (c p (φ k)) (Z p (φ k))
          (fun i => .bilinear (u i)) f) atTop (𝓝 z) := by
  classical
  let I := ι × (Σ j : ℕ, (Fin j → Bool) × ℕ)
  let E (d : I) := C(↥(Metric.closedBall (0:Fin d.2.1 → Space) ((d.2.2.2:ℝ)+1)),ℂ)
  let L (d : I) (n : ℕ) : E d →L[ℂ] ℂ :=
    windowFunctional d.2.2.2 (orderedWindow d.2.2.2) (fun _ h => h.1)
      (fun x : Fin d.2.1 → Lattice (N d.1 n) => fun i => position (a d.1 n) (x i))
      (chiralSample (N d.1 n) (a d.1 n) (β d.1 n) (c d.1 n) (Z d.1 n) d.2.2.1)
  choose b h using hb
  have hl (d : I) : ∀ᶠ n in atTop, ‖L d n‖ ≤ b d.1 d.2.1 d.2.2.2 d.2.2.1 := by
    filter_upwards [h d.1 d.2.1 d.2.2.2 d.2.2.1] with n hn
    refine le_trans ?_ hn
    exact windowFunctional_norm _ _ _ _ _ _ (chiralWindow_mem _ _)
  obtain ⟨ψ,φ,hφ,hψ⟩ := common_subseq E L
    (fun d => b d.1 d.2.1 d.2.2.2 d.2.2.1) hl
  refine ⟨φ,hφ,fun p j u f hf => ?_⟩
  obtain ⟨r,hr⟩ := orderedWindow_support f hf
  let d : I := (p,⟨j,u,r⟩)
  let g : E d := ⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩
  refine ⟨ψ d g,((hψ d).2 g).congr ?_⟩
  intro k
  have he := windowFunctional_eval r (orderedWindow r) (fun _ h => h.1)
    (fun x : Fin j → Lattice (N p (φ k)) => fun i => position (a p (φ k)) (x i))
    (chiralSample (N p (φ k)) (a p (φ k)) (β p (φ k)) (c p (φ k)) (Z p (φ k)) u)
    f f.continuous hr
  refine he.trans ?_
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chiralSample,← mul_assoc,mul_comm (f _)]
  rfl

end
end Paper.Occupied
