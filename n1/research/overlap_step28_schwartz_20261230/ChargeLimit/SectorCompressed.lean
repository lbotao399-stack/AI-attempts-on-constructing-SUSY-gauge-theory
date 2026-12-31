import ChargeLimit.SectorShort

/-! A regulator-wise window reduces the convergence tests from
4k+1 to 2⌊k/2⌋+1 per ordered probe. -/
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

def ShortSamples (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ)) :=
  ∀ n ∈ Finset.range (shortCount k), CauchySeq (rotated L l g (shortAngle k n))

def trimmed (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ)) (j : Range k) :=
  trim k j (fun t => limUnder atTop (rotated L l g t))

theorem short_converge (hl : L.Scaling) (hp : Protected L) (hg : TimeOrdered g)
    (h : ShortSamples L l g) (j : Range k) :
    Tendsto (probe L l g (pick j.val)) atTop (𝓝 (trimmed L l g j)) := by
  have he : probe L l g (pick j.val) = fun n =>
      trim k j (fun t => rotated L l g t n) := by
    funext n
    simp_rw [← probe_eq hl hg l]
    rw [probe,short_recover (hp n) _ _ hl.cutoff]
    rfl
  rw [he,trimmed]
  by_cases dj : (4:ℤ) ∣ j.val
  · simp only [trim,if_pos dj]
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro n hn
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (h n hn)
    rw [ha.limUnder_eq]
    exact ha.const_mul _
  simp only [trim,if_neg dj]
  exact tendsto_const_nhds

theorem compressed (hl : L.Scaling) (hp : Protected L) (l : Fin k → Paper.Field)
    (hg : TimeOrdered g) : ShortSamples L l g ↔ Samples L l g := by
  rw [criterion hl l hg]
  constructor
  · exact fun h f => (sector_limits hl (short_converge hl hp hg h) f).cauchySeq
  intro h n _
  rw [← probe_eq hl hg]
  exact h _

theorem same_recovery (hl : L.Scaling) (hp : Protected L) (hg : TimeOrdered g)
    (h : ShortSamples L l g) : trimmed L l g = recovered L l g := by
  funext j
  exact tendsto_nhds_unique (short_converge hl hp hg h j)
    (converge hl hg ((compressed hl hp l hg).mp h) j)

end ChargeLimit.Sector
