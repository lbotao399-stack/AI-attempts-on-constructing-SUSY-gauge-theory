import TargetLabelMotion.BarePanel
import TargetLabelMotion.Faithful

/-! The positive margin on a fixed panel is equivalent to a nonzero limiting
minor. The two data sets use the original mixing coefficients throughout. -/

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

theorem test_limit (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (q : Index → Slot Bare) :
    Tendsto (fun t : ℕ × ℕ => (table p N c β mix ref q (ψ t.1) (φ t.2)).det)
      stages (𝓝 (matrix X (fun i => (q i).map ι) W).det) := by
  simp only [Matrix.det_apply']
  refine tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetProd _ fun l _ => ?_
  exact entry h hc hp hS hW mono hn (q (σ l)) (unit l)

theorem test_iff (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (q : Index → Slot Bare) :
    test p N c β mix ref φ ψ q ↔
    (matrix X (fun i => (q i).map ι) W).det ≠ 0 := by
  have t := (test_limit h hc hp hS hW mono hn q).norm
  constructor
  · rintro ⟨ε,he,hf⟩
    exact norm_pos_iff.mp (he.trans_le (ge_of_tendsto_of_frequently t
      ((frequently_curry_iff _).mpr hf)))
  · intro h
    haveI := stages_neBot
    obtain ⟨ε,he,hε⟩ := exists_between (norm_pos_iff.mpr h)
    exact ⟨ε,he,(frequently_curry_iff _).mp (t.eventually (le_mem_nhds hε)).frequently⟩

theorem bare_detection (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    detectable X W ↔ ∃ q : Index → Slot Bare, test p N c β mix ref φ ψ q := by
  constructor
  · intro d
    obtain ⟨a,_,ha⟩ := (fixed_readings hc hp hS hW).mp d
    obtain ⟨g,hg⟩ := all_spectators h hc hp hS hW mono hn
    let q := fun i => (a i).map g
    refine ⟨q,(test_iff h hc hp hS hW mono hn q).mpr ?_⟩
    have e : matrix X (fun i => (q i).map ι) W = matrix X a W := by
      ext i j
      simp only [matrix, of_apply, q, Slot.map_map, hg]
    rw [e]
    exact (exact_witness hp hS hW a).mp ha
  · rintro ⟨q,hq⟩
    exact can_detect hc hp hS hW
      ((exact_witness hp hS hW _).mpr ((test_iff h hc hp hS hW mono hn q).mp hq))

end
end TargetLabelMotion

#print axioms TargetLabelMotion.test_limit
#print axioms TargetLabelMotion.test_iff
#print axioms TargetLabelMotion.bare_detection
