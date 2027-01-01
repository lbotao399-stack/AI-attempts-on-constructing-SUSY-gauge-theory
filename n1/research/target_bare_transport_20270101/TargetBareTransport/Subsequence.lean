import TargetBareTransport.Limits
import TargetReconstruction.Bounds.Diagonal
import TargetReconstruction.Bounds.Compose
import TargetReconstruction.Bounds.Array
import TargetReconstruction.Bounds.Support

/-! A single cutoff limit exists further down every subsequence. No reflection, Ward law, period limit or varying support theorem is used. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

open Bounds

theorem extract (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (b : X.Bounded c β)
    (g : ℕ → ℕ) (hg : StrictMono g) :
    ∃ (t : ℕ → ℕ) (T : ℕ → Word X.R → ℂ), StrictMono t ∧ X.CutoffLimit c β (g ∘ t) T := by
  obtain ⟨t,T,ht,q⟩ := diagonalNode ℕ X.R (fun m n => X.value c β m (g n))
    (fun m => OnTorus (p m)) X.countable (fun m => supportNode.1 _ (hp m)) (fun _ _ _ h => h.1)
    (fun m k K _ => .of_forall fun n => arrayNode c p N β Z X hc hp m (g n) k K)
    (fun m k K hK v f hf => by
      obtain ⟨C,e⟩ := b m _ (separate_word hK v hf)
      exact ⟨C,hg.tendsto_atTop.eventually e⟩)
  refine ⟨t,T,ht,fun m w hw => ?_⟩
  simpa only [word_get,Function.comp_apply] using
    (q m _ _ (onTorus_of_separate hw)).2 (fun j => (w.get j).1)
      (fun j => (w.get j).2) fun j => subset_rfl

theorem frequent_sequence {P : ℕ → Prop} (a : ∃ᶠ n in atTop, P n) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, P (g n) := by
  choose f hf hp using frequently_atTop.mp a
  let g : ℕ → ℕ := Nat.rec (f 0) fun _ x => f (x+1)
  refine ⟨g,strictMono_nat_of_lt_succ (fun i => ?_),fun i => ?_⟩
  · exact Nat.succ_le_iff.mp (hf (g i+1))
  · cases i with
    | zero => exact hp 0
    | succ i => exact hp (g i+1)

theorem full_test (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (b : X.Bounded c β)
    (v : ℕ → ℂ) (z : ℂ)
    (h : ∀ φ T, StrictMono φ → X.CutoffLimit c β φ T → Tendsto (v ∘ φ) atTop (𝓝 z)) :
    Tendsto v atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  by_contra fail
  obtain ⟨g,hg,always⟩ := frequent_sequence (P := fun n => ¬ dist (v n) z < ε)
    (not_eventually.mp fail)
  obtain ⟨t,T,ht,w⟩ := extract hc hp b g hg
  obtain ⟨n,good⟩ := (Metric.tendsto_nhds.mp (h _ _ (hg.comp ht) w) ε e).exists
  exact always (t n) good

end
end TargetBareTransport

#print axioms TargetBareTransport.extract
#print axioms TargetBareTransport.frequent_sequence
#print axioms TargetBareTransport.full_test
