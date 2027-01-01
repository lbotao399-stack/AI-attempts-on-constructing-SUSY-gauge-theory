import TargetLabelMotion.Observed

/-! The reference representatives cover the whole measured quotient.
There is no need to choose different inverses for different words. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem projected (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (u : Field → ℂ) :
    projection hc hp hS hW (X.b u) = projection hc hp hS hW (ι (ref u)) :=
  (same_profile hc hp hS hW _ _).mpr fun q => reference_row hc hp hS hW mono hn q u

theorem bare_onto (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    Function.Surjective ((projection hc hp hS hW).comp ι) := by
  intro v
  obtain ⟨r,rfl⟩ := onto hc hp hS hW v
  obtain ⟨u,v,rfl⟩ := h.labels r
  refine ⟨ref u + v,?_⟩
  simp only [LinearMap.comp_apply, map_add, projected hc hp hS hW mono hn]

theorem bare_section (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    ∃ s : profiles W →ₗ[ℂ] Bare, ∀ v, projection hc hp hS hW (ι (s v)) = v := by
  obtain ⟨s,e⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr (bare_onto h hc hp hS hW mono hn))
  exact ⟨s,fun v => DFunLike.congr_fun e v⟩

def pull (W : Word X.R → ℂ) (ι : Bare →ₗ[ℂ] X.R) (s : profiles W →ₗ[ℂ] Bare)
    (w : Word (profiles W)) : ℂ := W (relabel (ι ∘ s) w)

theorem original (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (s : profiles W →ₗ[ℂ] Bare) (e : ∀ v, projection hc hp hS hW (ι (s v)) = v)
    (w : Word X.R) (hw : Disjoined w) :
    pull W ι s (w.map fun x => (projection hc hp hS hW x.1, x.2)) = W w := by
  let g : X.R → X.R := fun r => ι (s (projection hc hp hS hW r))
  have a : ∀ (q : Slot X.R) r, W (q.fill (g r)) = W (q.fill r) :=
    fun q r => (same_profile hc hp hS hW _ _).mp (e (projection hc hp hS hW r)) q
  simpa only [pull,relabel,List.map_map,Function.comp_def,List.nil_append,g] using
    relabel_all a [] w (by simpa using hw)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.projected
#print axioms TargetLabelMotion.bare_onto
#print axioms TargetLabelMotion.bare_section
#print axioms TargetLabelMotion.pull
#print axioms TargetLabelMotion.original
