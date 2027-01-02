import TargetThinNull.Optimal
import TargetThinNull.Eliminate

/-! For each separated spectator the moving raw test is necessary as well as sufficient. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem equivalent (hc : IsCutoff c) (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {l : ℕ} {D : Fin l → SumOf X.R} {b : Fin l → ℂ} {q : Word X.R}
    (d : Disjoined q) (a : ∀ t ∈ combination b D, Disjoined (t.2 ++ q)) :
    trial X c β φ ψ D b q ↔
      applySum W₀ (extend (combination b D) q) = applySum W₀ (combination b D) * W₀ q := by
  refine ⟨eliminate hc hS hW grow d a,fun e ε he => ?_⟩
  have h := subtract hS hW grow d a
  rw [show connected W₀ (combination b D) q = 0 from sub_eq_zero.mpr e] at h
  have u := Metric.tendsto_nhds.mp h ε he
  rw [stages,eventually_curry_iff] at u
  apply u.frequently.mono
  intro i hi
  apply hi.frequently.mono
  intro n hn
  rw [dist_zero_right] at hn
  exact ⟨b,_,by simpa using he.le,canonical hc he.le hn.le⟩

end
end TargetThinNull

#print axioms TargetThinNull.equivalent
