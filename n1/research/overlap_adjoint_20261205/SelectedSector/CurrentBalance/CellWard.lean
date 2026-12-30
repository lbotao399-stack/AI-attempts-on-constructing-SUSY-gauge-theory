import SelectedSector.CellRead
import SelectedSector.WardRatio

/-! At the fixed probe it suffices to have recurrent small residuals. No convergence of the separate ordinary flux, or of the whole family of word evaluations, is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {D : Notes (fam.tr x)} {U : Fin 4 → TimeCurrent D} {q : ℕ} {θ : Label} {a B : ℝ}

def cellResidual (D : Notes (fam.tr x)) (U : Fin 4 → TimeCurrent D)
    (q : ℕ) (θ : Label) (i : ℕ) (c : ℕ → ℕ) (a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ n in atTop,
    |4*(fam.tr x).side i^4 * fluxGap U (cellFlux q) i (c n) - a*traceGap D θ i (c n)| ≤ ε

theorem cell_ward_bound (lim : LimitsAt S x i c H r e) (compare : traceComparison D θ i c)
    (per : Tendsto (fun n => readFluxP U (cellFlux q) i (c n)) atTop (𝓝 0))
    (ward : cellResidual D U q θ i c a)
    (low : ∀ᶠ n in atTop, |readFluxA U (cellFlux q) i (c n)| ≤ B) :
    |a*e| ≤ B := by
  let v := 4*(fam.tr x).side i^4
  have hv : 0 < v := mul_pos (by norm_num) (pow_pos (side_pos _ _) _)
  have hr := lim.pos
  have y := (lim.ratio.const_mul v).mul per
  have g := (y.sub ((trace_limit lim compare).const_mul a)).abs
  have w := g.sub ((lim.ratio.const_mul v).abs.mul_const B)
  have b : |v*r*0 - a*(v*r*e)| - |v*r| * B ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add]
    refine le_of_tendsto_of_frequently w (((ward ε he).and_eventually low).mono ?_)
    intro n h
    let R := ratio ((fam.tr x).size i (c n)) ((fam.tr x).β i (c n))
    let A := readFluxA U (cellFlux q) i (c n)
    let P := readFluxP U (cellFlux q) i (c n)
    let T := traceGap D θ i (c n)
    have eq : v*R*P-a*T = (v*(R*(P-A))-a*T) + v*R*A := by ring
    change |v*R*P-a*T| - |v*R| * B ≤ ε
    rw [eq]
    have bb : |v*R*A| ≤ |v*R| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)
    exact sub_le_iff_le_add.mpr ((abs_add_le _ _).trans (add_le_add h.1 bb))
  rw [mul_zero,zero_sub,abs_neg,show a*(v*r*e) = v*r*(a*e) by ring,
    abs_mul,sub_nonpos] at b
  exact le_of_mul_le_mul_left b (abs_pos.mpr (by positivity))

#print axioms XuGap.SelectedSector.cellResidual
#print axioms XuGap.SelectedSector.cell_ward_bound
end XuGap.SelectedSector
