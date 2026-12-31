import ChargeLimit.SectorResolution

/-! The same 4k+1 angles recover all literal sectors, using the
contact-corrected rotation at coincident inputs. -/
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

theorem literal_recover (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) {j : ℤ} (hj : |j| ≤ 2*(k:ℤ)) :
    measured β c (pick j) Z l x = extract k j
      (fun t => expectation β c (fun U => action N t (letters Z l x U))) := by
  have he (t : ℝ) : expectation β c (fun U => action N t (letters Z l x U)) =
      ∑ q : Range k, phase t q.val * measured β c (pick q.val) Z l x :=
    (measured_theta β hc t Z l x).symm.trans (resolution β hc (phase t) Z l x)
  simp_rw [he]
  rw [extract_sum (fun q : Range k => q.val)
    (fun q => measured β c (pick q.val) Z l x) hj bounded]
  let p : Range k := ⟨j,Finset.mem_Icc.mpr (abs_le.mp hj)⟩
  rw [Finset.sum_eq_single p]
  · simp [pick,p]
  · intro q _ hq
    have h : q.val ≠ j := fun e => hq (Subtype.ext e)
    simp [pick,h]
  exact fun h => (h (Finset.mem_univ p)).elim

def observed (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * g (fun j => position a (x j)) * measured β c f Z l x

theorem literal_ordered (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) {g : 𝓢(Points k,ℂ)} (hg : TimeOrdered g) :
    observed N a β c f Z l g = correlation N a β c f Z l g := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : g (fun j => position a (x j)) = 0
  · simp only [h,mul_zero,zero_mul]
  rw [measured_separated β c f Z l (ordered_injective hg h)]

theorem literal_unweighted (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :
    observed N a β c (fun _ => 1) Z l g = latticeCorrelation (N:=N) a β c Z l g := by
  simp only [observed,measured,one_mul]
  rfl

end ChargeLimit.Sector
