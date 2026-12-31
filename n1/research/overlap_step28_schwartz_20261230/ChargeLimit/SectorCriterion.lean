import ChargeLimit.SectorLimits

/-! Cauchy convergence against every index source is equivalent
to that of a finite list of ordinary target readings. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

def Samples (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ)) :=
  ∀ n ∈ Finset.range (count k), CauchySeq (rotated L l g (angle (count k) n))

def recovered (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ))
    (j : Range k) := extract k j.val (fun t => limUnder atTop (rotated L l g t))

theorem converge (hl : L.Scaling) (hg : TimeOrdered g) (h : Samples L l g)
    (j : Range k) :
    Tendsto (probe L l g (pick j.val)) atTop (𝓝 (recovered L l g j)) := by
  have he : probe L l g (pick j.val) = fun n =>
      extract k j.val (fun t => rotated L l g t n) := by
    funext n
    rw [probe,literal_ordered _ _ _ _ _ _ _ hg,ordered_recover _ _ _ hl.cutoff _ _ hg (bounded j)]
    rfl
  rw [he,recovered]
  unfold extract
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro n hn
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (h n hn)
  dsimp only
  rw [ha.limUnder_eq]
  exact ha.const_mul _

theorem criterion (hl : L.Scaling) (l : Fin k → Paper.Field) (hg : TimeOrdered g) :
    Samples L l g ↔ ∀ f : ℂ → ℂ, CauchySeq (probe L l g f) := by
  constructor
  · exact fun h f => (sector_limits hl (converge hl hg h) f).cauchySeq
  intro h n _
  rw [← probe_eq hl hg]
  exact h _

end ChargeLimit.Sector
