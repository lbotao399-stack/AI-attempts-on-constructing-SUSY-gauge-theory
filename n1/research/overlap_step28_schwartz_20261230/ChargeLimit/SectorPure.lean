import ChargeLimit.SectorContinuous

/-! In the special case of charge-preserving mixing each ordered
word has a single known index, including words of total charge zero. -/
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

lemma Respects.total_eq (hr : Respects Z) {m : Fin k → Paper.Field} (h : entry Z l m ≠ 0) :
    total l = total m :=
  Finset.sum_congr rfl fun i hi => hr _ _ ((Finset.prod_ne_zero_iff.mp h) i hi)

theorem Respects.support (hr : Respects Z) (hc : IsCutoff c) (h : density β c Z l x U ≠ 0) :
    index U = total l := by
  obtain ⟨m,hm,he⟩ := Sector.support hc h
  rw [he,hr.total_eq hm]

theorem Respects.formula (hr : Respects Z) (hc : IsCutoff c) (β : ℝ) (f : ℂ → ℂ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    source β c f Z l x = f (total l) *
      expectation β c (fun U => complete Z U (sites l x)) := by
  have he (U : GaugeField (N*2)) : f (index U) * density β c Z l x U =
      f (total l) * density β c Z l x U := by
    by_cases h : density β c Z l x U = 0
    · rw [h,mul_zero,mul_zero]
    rw [hr.support hc h]
  simp_rw [source,he]
  rw [integral_const_mul,mul_div_assoc]
  rfl

theorem Respects.ordered (hr : Respects Z) (hc : IsCutoff c) (N : ℕ+) (a β : ℝ)
    (l : Fin k → Paper.Field) (hg : TimeOrdered g) (f : ℂ → ℂ) :
    observed N a β c f Z l g = f (total l) * latticeCorrelation (N:=N) a β c Z l g := by
  rw [← literal_unweighted,literal_ordered _ _ _ _ _ _ _ hg,
    literal_ordered _ _ _ _ _ _ _ hg]
  simp only [correlation,hr.formula hc,one_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pure_limit (hr : ∀ᶠ n in atTop, Respects (L.Z n)) (hl : L.Converges)
    (l : Fin k → Paper.Field) (hg : TimeOrdered g) (f : ℂ → ℂ) :
    Tendsto (probe L l g f) atTop (𝓝 (f (total l) * L.table.get l g)) := by
  refine ((hl.limit l g hg).const_mul _).congr' ?_
  filter_upwards [hr] with n hn
  exact (hn.ordered hl.cutoff _ _ _ l hg f).symm

end ChargeLimit.Sector
