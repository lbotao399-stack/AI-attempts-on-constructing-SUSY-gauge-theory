import ChargeLimit.SectorObservable

/-! Finite resolution of the actual expectation, without excluding
any contact terms. The zero-sector entry is a restricted numerator
divided by the same full vacuum as all other entries. -/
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

abbrev Range (k : ℕ) := {q : ℤ // q ∈ Finset.Icc (-(2*(k:ℤ))) (2*(k:ℤ))}

lemma bounded (q : Range k) : |q.val| ≤ 2*(k:ℤ) := abs_le.mpr (Finset.mem_Icc.mp q.property)

lemma detects (hc : IsCutoff c) (h : weighted β c (letters Z l x) U ≠ 0) :
    ∃ q : Range k, index U = (q.val:ℂ) := by
  change (wilsonWeight β c U : ℂ) *
      reading (opposite N) (fermionLinks U) (letters Z l x U) ≠ 0 at h
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  obtain ⟨q,hq,he⟩ := (Degree.literal Z l x U).index_bound _ _
    ((wilsonFamily N β hc).regular U (by exact_mod_cast hu)) hv
  refine ⟨⟨q,Finset.mem_Icc.mpr (abs_le.mp ?_)⟩,hq⟩
  exact_mod_cast he

lemma select_sum (q : Range k) (f : ℂ → ℂ) :
    ∑ j : Range k, f j.val * pick j.val q.val = f q.val := by
  rw [Finset.sum_eq_single q]
  · simp [pick]
  · intro j _ h
    have h' : q.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    simp [pick,h']
  exact fun h => (h (Finset.mem_univ q)).elim

theorem resolution (β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    measured β c f Z l x =
      ∑ j : Range k, f j.val * measured β c (pick j.val) Z l x := by
  have he (U : GaugeField (N*2)) : f (index U) * weighted β c (letters Z l x) U =
      ∑ j : Range k, f j.val * (pick j.val (index U) * weighted β c (letters Z l x) U) := by
    by_cases h : weighted β c (letters Z l x) U = 0
    · simp [h]
    obtain ⟨q,hq⟩ := detects hc h
    simp only [hq,← mul_assoc,← Finset.sum_mul,select_sum]
  have hi (j : Range k) : Integrable
      (fun U => f j.val * (pick j.val (index U) * weighted β c (letters Z l x) U))
        (gaugeMeasure (N*2)) := (measured_integrable β hc (pick j.val) Z l x).const_mul _
  rw [measured]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hi j),Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,mul_div_assoc,measured]

end ChargeLimit.Sector
