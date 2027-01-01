import TargetGenerationWords.ErrorRows

/-! A target can be exchanged for the fitted bare reference in any disjoint word. This uses only its original torus null identity, before any point reconstruction. -/

namespace TargetGenerationWords
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetBareDifferences (moves lifts choose_pair action move_lift)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {σ : V → X.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable {A : ℕ → Set V} {f : Test} {U : Set Space} {v : V}
theorem target_null (null : NullReference X ι c β ref)
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hφ : StrictMono φ) (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (r : ∀ v, π (σ v) = v)
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w)
    (a : Field → ℂ) :
    NullOn W' ⊤ (π (X.b a) - π (ι (ref a))) := by
  intro u w f _ b
  let pull := fun y : Word V => y.map (fun e => (σ e.1,e.2))
  let x := pull u ++ (X.b a - ι (ref a),f) :: pull w
  have eq : (x.map fun e => (π e.1,e.2)) = u ++ (π (X.b a) - π (ι (ref a)),f) :: w := by
    simp [x,pull,Function.comp_def,r]
  have dis : Disjoined x := unproject π _ (eq.symm ▸ b)
  rw [← eq,hl x dis]
  apply tendsto_nhds_unique (hW x dis)
  exact tendsto_const_nhds.congr' ((TargetLabelMotion.eventual_separation hp dis).mono
    fun m hm => (null φ S hφ hS (ψ m) a (pull u) (pull w) f hm).symm)

theorem from_bare (h : IsBare X mix ι) (onto : Function.Surjective π)
    (s : Words.SmearedLaws W') (g : ∀ a, NullOn W' ⊤ (π (X.b a) - π (ι (ref a))))
    {D : Fin 4 → V →ₗ[ℂ] V}
    (b : ∀ y, ∃ x ∈ jetSpan D A, NullOn W' ⊤ (π (ι y) - x)) : covered W' D A := by
  intro v
  obtain ⟨r,rfl⟩ := onto v
  obtain ⟨a,y,rfl⟩ := h.labels r
  obtain ⟨x,hx,n⟩ := b (ref a + y)
  refine ⟨x,hx,?_⟩
  intro u w f _ d
  have e : π (X.b a + ι y) - x =
      (π (X.b a) - π (ι (ref a))) + (π (ι (ref a + y)) - x) := by
    simp only [map_add]
    abel
  let L := insertLabel s d
  change L _ = 0
  rw [e,map_add]
  exact (congrArg₂ (· + ·)
    (g a u w f (fun _ _ => Submodule.mem_top) (by
      apply by_tests d
      simp))
    (n u w f (fun _ _ => Submodule.mem_top) (by
      apply by_tests d
      simp))).trans (add_zero _)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.target_null
#print axioms TargetGenerationWords.from_bare
