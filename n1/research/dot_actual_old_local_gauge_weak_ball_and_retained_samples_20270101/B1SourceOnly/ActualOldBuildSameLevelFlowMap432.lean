import ActualOldLevelFlowPhysicalInvariantStart432
import LevelFlow.Supply

/-! The literal chosen single-map construction from native
LevelFlow charts on the original ordered release region.
Chart is shared for ALL pure inputs at that weight/lattice.
Do not choose an unrelated R0 or assume a pre-existing equality.
The true physical chart/price/source population remains required. -/
noncomputable section
open Filter Topology Set
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
namespace LevelFlow
variable {tr:Trajectory}
variable (s:Region)(C:∀d i N,s d i N→Chart d)
def actualOldPhysicalChartColumns432:Columns:=fun d=>
  { toFun:=fun v i N=>if h:s d i N then (C d i N h).column v else 0
    map_add':=by
      intro v w
      funext i N
      split <;> simp only [Pi.add_apply,map_add,zero_add]
    map_smul':=by
      intro c v
      funext i N
      split <;> simp only [Pi.smul_apply,map_smul,smul_zero] }

local notation "Cols" => actualOldPhysicalChartColumns432 s C

theorem actualOldPhysicalChartColumns_at432 (d i N:ℕ)(h:s d i N)(v:Label):
    Cols d v i N=(C d i N h).column v:=by
  unfold actualOldPhysicalChartColumns432
  exact dif_pos h

variable (hGood:∀d i N,∀h:s d i N,(C d i N h).good)

/-- Native Chart.filtered pays the actual dimension.
Actual uniform chronological prices, in the literal emitted
coefficient units of that SAME chart, supply the bound. -/
theorem actualOldPhysicalChartColumns_priced432
    (hCost:∀d v,PureWeight d v→∀γ l,∀ε>0,∃B:ℝ,∀i N,∀h:s d i N,
      ‖coeff l ((C d i N h).column v γ)‖≤
        B*tr.a N^(-ε-((d:ℝ)-2*γ.length-wordWeight l)/2)):
    Priced tr s Cols:=by
  intro d v hv
  constructor
  · intro i N hs γ
    rw [actualOldPhysicalChartColumns_at432 s C d i N hs v]
    exact (C d i N hs).filtered (hGood d i N hs) hv.mem γ
  · intro γ l ε he
    obtain ⟨B,hB⟩:=hCost d v hv γ l ε he
    refine ⟨B,fun i N hs=>?_⟩
    rw [actualOldPhysicalChartColumns_at432 s C d i N hs v]
    exact hB i N hs

variable (B:Label→ₗ[ℂ]Raw)(hB:Lift B)

/-- Exact original selected map: WeightTurn.build once from the
actual computed columns, switch to SAME original bare lift on
inactive weights/lattices. Native LevelFlow supplies comparison
on that map because the emitted numerical chart is literally
the chosen map on each active pure input. -/
theorem actualOldBuildSameLevelFlowMap432
    (hRelease:Release s)
    (hCost:∀d v,PureWeight d v→∀γ l,∀ε>0,∃D:ℝ,∀i N,∀h:s d i N,
      ‖coeff l ((C d i N h).column v γ)‖≤
        D*tr.a N^(-ε-((d:ℝ)-2*γ.length-wordWeight l)/2)):
    ∃ R:Renormalization tr,
      fam R=combine (switched s Cols B) ∧ Supplied R:=by
  obtain ⟨R,hR,_⟩:=WeightTurn.build (actualOldPhysicalChartColumns_priced432
    (tr:=tr) s C hGood hCost) hB
  refine ⟨R,hR,released hRelease (fun d i N h=>?_ )⟩
  refine ⟨C d i N h,hGood d i N h,?_⟩
  intro v hv
  let W:=C d i N h
  have hAt:fam R v i N=W.column v:=
    (realized hR d v hv i N h).trans (actualOldPhysicalChartColumns_at432 s C d i N h v)
  apply (recording (hGood d i N h) hv).mpr
  change fam R v-repeatRow (W.column v)∈NullTwist.kernelAt tr i N
  have hz:(fam R v-repeatRow (W.column v)) i N=0:=by
    change fam R v i N-W.column v=0
    rw [hAt,sub_self]
  intro γ U x
  simp [hz]

end LevelFlow
