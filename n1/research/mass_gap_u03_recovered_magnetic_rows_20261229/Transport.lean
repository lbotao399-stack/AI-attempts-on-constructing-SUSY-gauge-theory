import Recovered.Compression
import Recovered.Series

/-! Sum the exact marked coefficients before evaluation on the physical links. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryCompleteCanonicalMass948
variable {T : RootedRoster k a}
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {P : BlockMap T n}

theorem physical_row (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a)
    (h : window n k a) (i : Slot n) (y : Site n) :
    (∀ f : PhysicalSpin, Summable (fun l => ‖P.entry A i (y,f) l‖)) ∧
    (∑ f : PhysicalSpin, ‖P.read A i (y,f)‖) ≤
    (∑' l, cost T.F T.d T.ρ a (P.sites i.1) (P.sites y) l) * unitPrice s n :=
  sum_weighted (g := fun f l => P.entry A i (y,f) l) (T.hsum _ _)
    (charge_row P q ha h i y)

theorem physical_col (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a)
    (h : window n k a) (x : Site n) (j : Slot n) :
    (∑ f : PhysicalSpin, ‖P.read A (x,f) j‖) ≤
    (∑' l, cost T.F T.d T.ρ a (P.sites x) (P.sites j.1) l) * unitPrice s n :=
  (sum_weighted (g := fun f l => P.entry A (x,f) j l) (T.hsum _ _)
    (charge_col P q ha h x j)).2

theorem physical_edges (P : BlockMap T n)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (ha : 0 ≤ a) (h : window n k a) :
    P.family.absRead (sample A P.mark) ∧
    edges (P.read A) (T.mass * unitPrice s n) := by
  letI := T.finite
  have b := roster_budget T
  refine ⟨fun i j => (physical_row P q ha h i j.1).1 j.2,?_,?_⟩
  · intro i
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun y _ => (physical_row P q ha h i y).2)).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (price_nonneg _ _)
    exact (P.sites.sum_comp
      (fun y => ∑' l, cost T.F T.d T.ρ a (P.sites i.1) y l)).trans_le (b.2.1 _)
  · intro j
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (fun x _ => physical_col P q ha h x j)).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (price_nonneg _ _)
    exact (P.sites.sum_comp
      (fun x => ∑' l, cost T.F T.d T.ρ a x (P.sites j.1) l)).trans_le (b.2.2 _)

#print axioms XuGap.MagneticGrid.Recovered.physical_row
#print axioms XuGap.MagneticGrid.Recovered.physical_col
#print axioms XuGap.MagneticGrid.Recovered.physical_edges

end XuGap.MagneticGrid.Recovered
end
