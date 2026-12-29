import HistoryTelescoping

/-!
# Exact grid casts for physical columns and terminal patches
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory}

def changeGrid (eq : n = m) (f : Config m → ℝ) : Config n → ℝ :=
  eq.symm ▸ f

def PatchTest.onGrid (eq : n = m) (p : PatchTest m) : PatchTest n :=
  eq.symm ▸ p

theorem changeGrid_int (eq : n = m) (f : Config m → ℝ) :
    (∫ U, changeGrid eq f U ∂linkMeasure n) = ∫ V, f V ∂linkMeasure m := by
  subst m
  rfl

theorem changeGrid_nonneg (eq : n = m) {f : Config m → ℝ} (q : ∀ V, 0 ≤ f V) :
    ∀ U, 0 ≤ changeGrid eq f U := by
  subst m
  exact q

theorem PatchTest.read_grid (eq : n = m) (p : PatchTest m) (f : Config n → ℝ) :
    (p.onGrid eq).read f = p.read (changeGrid eq.symm f) := by
  subst m
  rfl

theorem changeGrid_integrable (eq : n = m) {f : Config m → ℝ} (q : Integrable f (linkMeasure m)) :
    Integrable (changeGrid eq f) (linkMeasure n) := by
  subst m
  exact q

variable {S : MagneticScales}

theorem TaylorHistory.finest {σ : HistoryScale} (h : TaylorHistory t σ) (b : Micro S)
    (side : t.side t.depth = S.n) (L : σ.L = b.L) (N : t.depth = b.N) :
    t.side 0 = b.side := by
  rw [h.fitted.2.2,side,L,N,mul_comm]
  rfl

def StepDensities.starts (f : StepDensities t) {b : Micro S} (y : Column b)
    (eq : t.side 0 = b.side) :=
  f.value 0 (Nat.zero_le _) = changeGrid eq (fun U => Real.exp (-b.u) * y.density U)

def StepDensities.lastValue (f : StepDensities t) (eq : t.side t.depth = m) :=
  changeGrid eq.symm (f.value t.depth le_rfl)

theorem StepDensities.initial {b : Micro S} {y : Column b} {f : StepDensities t}
    {eq : t.side 0 = b.side} (h : f.starts y eq) :
    (∀ U, 0 ≤ f.value 0 (Nat.zero_le _) U) ∧
      (∫ U, f.value 0 (Nat.zero_le _) U ∂linkMeasure (t.side 0)) = y.compensated := by
  rw [show f.value 0 _ = _ from h,changeGrid_int,integral_const_mul]
  exact ⟨changeGrid_nonneg eq (fun U => mul_nonneg (Real.exp_pos _).le (density_nonneg y U)),rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.changeGrid_int
#print axioms XuGap.MagneticGrid.changeGrid_nonneg
#print axioms XuGap.MagneticGrid.PatchTest.read_grid
#print axioms XuGap.MagneticGrid.changeGrid_integrable
#print axioms XuGap.MagneticGrid.TaylorHistory.finest
#print axioms XuGap.MagneticGrid.StepDensities.initial
