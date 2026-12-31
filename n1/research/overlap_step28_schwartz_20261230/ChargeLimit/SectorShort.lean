import ChargeLimit.SectorWindow
import ChargeLimit.SectorJets
import ChargeLimit.AxialLimit

/-! Recovery from a compressed set of angles on an index window. -/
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

def trim (k : ℕ) (j : Range k) (F : ℝ → ℂ) :=
  if (4:ℤ) ∣ j.val then
    (∑ n ∈ Finset.range (shortCount k), phase (shortAngle k n) (-j.val) *
      F (shortAngle k n)) / (shortCount k:ℂ)
  else 0

theorem trim_series (v : Range k → ℂ) (h : ∀ q : Range k, ¬ (4:ℤ) ∣ q.val → v q = 0)
    (j : Range k) : trim k j (series v) = v j := by
  rw [trim]
  split
  next dj =>
    have hs : (shortCount k:ℂ) ≠ 0 := by exact_mod_cast (short_pos k).ne'
    simp only [series,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm,Finset.sum_div,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [← Finset.sum_mul,short_orthogonal (bounded j) (bounded j) dj dj,if_pos rfl,
        mul_comm,mul_div_cancel_right₀ _ hs]
    intro q _ hq
    rw [← Finset.sum_mul]
    by_cases dq : (4:ℤ) ∣ q.val
    · rw [short_orthogonal (bounded j) (bounded q) dj dq,
        if_neg (fun e => hq (Subtype.ext e)),zero_mul,zero_div]
    rw [h q dq,mul_zero,zero_div]
  next dj => exact (h j dj).symm

theorem short_recover (hw : IndexWindow N c) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) (j : Range k) :
    observed N a β c (pick j.val) Z l g =
      trim k j (fun t => observed N a β c (phase t) Z l g) := by
  have he : (fun t => observed N a β c (phase t) Z l g) =
      series (fun q : Range k => observed N a β c (pick q.val) Z l g) :=
    funext fun t => observed_sum N a β hc (phase t) Z l g
  rw [he,trim_series]
  intro q hq
  simp [observed,measured_zero hw β Z l _ hq]

end ChargeLimit.Sector
