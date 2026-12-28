import ChartBound

/-!
# All chart pairs survive both limits on a common pair of subsequences
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
structure LocalReadings (L : OrderedBoxes v w d A l) (c : Cover ρ) where
  finite : c.centers × c.centers → ℕ → ℂ
  out : c.centers × c.centers → ℂ
  limit : readsAlong L (c.pieces A l (3^p.j)) finite out

theorem local_selection : ∃ L' : OrderedBoxes v w d A l, L'.value = L.value ∧
    Nonempty (LocalReadings L' c) := by
  obtain ⟨L',h,f,g,q⟩ := select_family L (pieces_bound L c)
  exact ⟨L',h,⟨⟨f,g,q⟩⟩⟩

variable (D : LocalReadings L c)

theorem local_inner_sum (i : ℕ) :
    (∑ t, D.finite t i) = (L.ratio i : ℂ) := by
  have b := tendsto_finset_sum univ (fun t _ => D.limit.1 t i)
  simp_rw [pieces_sum] at b
  exact tendsto_nhds_unique b (Complex.continuous_ofReal.continuousAt.tendsto.comp (ratio_inner L i))

theorem local_outer_sum :
    (∑ t, D.out t) = (L.value : ℂ) := by
  have b := tendsto_finset_sum univ (fun t _ => D.limit.2 t)
  simp_rw [local_inner_sum] at b
  exact tendsto_nhds_unique b (Complex.continuous_ofReal.continuousAt.tendsto.comp (ratio_outer L))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.local_selection
#print axioms XuGap.MagneticGrid.local_inner_sum
#print axioms XuGap.MagneticGrid.local_outer_sum
