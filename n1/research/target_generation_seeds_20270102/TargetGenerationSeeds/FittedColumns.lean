import TargetGenerationSeeds.Limits

/-! Code the moving relation into the undifferentiated copy of the difference family. The same compact set controls all exterior contexts. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetBareDifferences
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)
variable {K : Submodule ℂ V} {a : Words.SmearedLaws W'}
open TargetBareClover (orbit complete mixtures allowed)
variable {J : Set (List Letter)}
open TargetBareTransport (words)
open TargetBareSeeds (embedSeed embed_bare embed_target embedded_adjoint seed_limit pull)
variable {Y : RawArray p N Z} {κ : Bare →ₗ[ℂ] Y.R}
  {B : ℕ → Set Y.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable (k : IsBare Y (mixtures F) κ) (h : IsBare X (family p N F) ι)
variable {I : Type} [Fintype I] {v : Bare} {x : I → Bare} {C0 : Set (I → ℂ)} {U : Set Bare}
theorem code_occurs (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+)
    (e : occurs (mixtures F) φ ψ v x C0) :
    occurs (family p N F) φ ψ (code [] v) (fun j => code [] (x j)) C0 := by
  unfold occurs
  simp only [family_path]
  exact e

include h in
theorem fit_in_span (a : Words.SmearedLaws W') (hc : IsCutoff c)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (onto : Function.Surjective π)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (compact : IsCompact C0) (e : occurs (mixtures F) φ ψ v x C0)
    (b : ∀ j, baseLabel π ι (x j) ∈ reach a D' A) :
    baseLabel π ι v ∈ reach a D' A := by
  obtain ⟨r,_,g⟩ := compressed a h hc hp hS hW onto hl compact (code_occurs p N e)
  change baseLabel π ι v - (∑ j, r j • baseLabel π ι (x j)) ∈ invisible a at g
  exact exchange a g ((reach a D' A).sum_mem fun j _ => (reach a D' A).smul_mem _ (b j))

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.code_occurs
#print axioms TargetGenerationSeeds.fit_in_span
