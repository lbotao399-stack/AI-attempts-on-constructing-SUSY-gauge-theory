import LossMean

/-!
# Projection error for the actual mean row and any common comparison
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {ι κ τ α : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype α]
variable {a : State n} {f : ι → Fields n} {g : κ → Fields n}
variable {r d : ℝ} {P : α → Matrix τ ι ℂ}
variable [DecidableEq ι] [DecidableEq τ] [Nonempty α]

def placementVariance (r : ℝ) (P : α → Matrix τ ι ℂ) (Y : Matrix τ ι ℂ)
    (f : ι → Fields n) (g : κ → Fields n) (a : State n) :=
  (Fintype.card α:ℝ)⁻¹ * ∑ q, sumProbe (mixColumns (rowResidual r (P q) Y) f) g a

theorem placementVariance.eq (p : ∀ q, scaledRows (P q) r)
    (Y : Matrix τ ι ℂ) (f : ι → Fields n) (g : κ → Fields n) (a : State n) :
    placementVariance r P Y f g a = r * (r * sumProbe f g a -
      sumProbe (mixColumns (meanRows P) f) g a +
      sumProbe (mixColumns (Y-meanRows P) f) g a) := by
  have h := congrArg (traceRead a f g) (rowResidual.mean p Y)
  rw [traceRead.mean,traceRead.scale,map_add,map_sub,traceRead.scale,traceRead.one,
    traceRead.gram,traceRead.gram] at h
  simp_rw [traceRead.gram] at h
  exact h

omit [DecidableEq τ] [Nonempty α] in
theorem placementVariance.nn (x : pairCone a) (u : plusFamily f) (v : plusFamily g)
    (r : ℝ) (P : α → Matrix τ ι ℂ) (Y : Matrix τ ι ℂ) :
    0 ≤ placementVariance r P Y f g a :=
  mul_nonneg (by positivity) (sum_nonneg fun q _ => sumProbe.nonneg x (u.mix _) v)

theorem placementVariance.best (p : ∀ q, scaledRows (P q) r) (f : ι → Fields n)
    (g : κ → Fields n) (a : State n) :
    placementVariance r P (meanRows P) f g a =
      r * (r * sumProbe f g a - sumProbe (mixColumns (meanRows P) f) g a) := by
  have zero : mixColumns (0 : Matrix τ ι ℂ) f = 0 := by funext k; simp [mixColumns]
  rw [placementVariance.eq p,sub_self,zero]
  simp [sumProbe.eval,response_at_zero]

theorem placementVariance.split (p : ∀ q, scaledRows (P q) r) (Y : Matrix τ ι ℂ)
    (f : ι → Fields n) (g : κ → Fields n) (a : State n) :
    placementVariance r P Y f g a = placementVariance r P (meanRows P) f g a +
      r * sumProbe (mixColumns (Y-meanRows P) f) g a := by
  rw [placementVariance.eq p,placementVariance.best p,mul_add]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.placementVariance.eq
#print axioms XuGap.MagneticGrid.Centered.placementVariance.nn
#print axioms XuGap.MagneticGrid.Centered.placementVariance.best
#print axioms XuGap.MagneticGrid.Centered.placementVariance.split

/-!
# Decomposition into the exact original placement variance and discarded output columns
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
variable {α : Type} [Fintype α] [Nonempty α] {P : α → Matrix (Slot m) (Slot n) ℂ}
variable {r d : ℝ} {F G : Set (Site n)} {H J : Set (Site m)} {a : State n}
def outside (A : Matrix (Slot m) (Slot n) ℂ) (F : Set (Site n)) (H : Set (Site m)) :=
  mixColumns A (regionSlots F) - taken A H

theorem oneLoss.decompose (p : ∀ q, scaledRows (P q) r) (t : inRange (meanRows P) d)
    (c : coversRegion F H d) (J : Set (Site m)) (a : State n) :
    r * oneLoss r (meanRows P) F H J a =
      placementVariance r P (meanRows P) (regionSlots F) (taken (meanRows P) J) a +
      r * sumProbe (outside (meanRows P) F H) (taken (meanRows P) J) a := by
  have h := sumProbe.keep (p:=mixColumns (meanRows P) (regionSlots F))
    (q:=taken (meanRows P) H) (region_column c t) (taken (meanRows P) J) a
  rw [oneLoss,retained,placementVariance.best p,←h,outside]
  ring

theorem oneLoss.variance_le (p : ∀ q, scaledRows (P q) r) (t : inRange (meanRows P) d)
    (c : coversRegion F H d) (J : Set (Site m)) (pos : pairCone a) (s : 0 ≤ r) :
    placementVariance r P (meanRows P) (regionSlots F) (taken (meanRows P) J) a ≤
      r * oneLoss r (meanRows P) F H J a := by
  rw [oneLoss.decompose p t c]
  exact le_add_of_nonneg_right (mul_nonneg s (sumProbe.nonneg pos
    (((plus_region F).mix _).sub (t.taken_plus H)) (t.taken_plus J)))

theorem oneLoss.smooth [NeZero n] [NeZero m] (odd : Odd m) (z : ℝ) (U : Config (n*m))
    {F : Set (Site (n*m))} {H : Set (Site n)}
    (c : coversRegion F H (2*((n:ℝ)⁻¹-((n*m:ℕ):ℝ)⁻¹))) (J : Set (Site n)) (a : State (n*m)) :
    let r := Real.exp z / m
    let A := smoothRows n m z U
    r * oneLoss r A F H J a =
      placementVariance r (shiftedRows n m z U) A (regionSlots F) (taken A J) a +
      r * sumProbe (outside A F H) (taken A J) a :=
  oneLoss.decompose (shifted_gram z U) (smooth_estimate odd z U).reach c J a

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.oneLoss.decompose
#print axioms XuGap.MagneticGrid.Centered.oneLoss.variance_le
#print axioms XuGap.MagneticGrid.Centered.oneLoss.smooth
