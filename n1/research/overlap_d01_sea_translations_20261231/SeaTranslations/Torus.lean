import SeaTranslations.Basis

/-! The origin generates the entire discrete torus by forward steps, with no restriction on the period other than positivity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

theorem along_axis {α : Type*} (p : Fin n → α)
    (e : ∀ x, p x = p (x + 1)) (a : Fin n) : p a = p 0 := by
  have h : ∀ k : ℕ, p (k : Fin n) = p 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,← e,ih]
  simpa using h a.val

theorem at_zero {α : Type*} (f : Site n → α) (e : ∀ (x : Site n) (ν : Fin 4),
    f x = f (advance x ν)) (x : Site n) : f x = f (0,0,0,0) := by
  rcases x with ⟨a,b,c,d⟩
  have ha := along_axis (fun i => f (i,b,c,d))
    (fun i => by simpa [advance] using e (i,b,c,d) 0) a
  have hb := along_axis (fun i => f (0,i,c,d))
    (fun i => by simpa [advance] using e (0,i,c,d) 1) b
  have hc := along_axis (fun i => f (0,0,i,d))
    (fun i => by simpa [advance] using e (0,0,i,d) 2) c
  have hd := along_axis (fun i => f (0,0,0,i))
    (fun i => by simpa [advance] using e (0,0,0,i) 3) d
  exact ha.trans (hb.trans (hc.trans hd))

theorem on_torus {α : Type*} (f : Site n → α)
    (e : ∀ x ν, f x = f (advance x ν)) (x y : Site n) :
    f x = f y := (at_zero f e x).trans (at_zero f e y).symm

#print axioms XuGap.SeaTranslations.along_axis
#print axioms XuGap.SeaTranslations.at_zero
#print axioms XuGap.SeaTranslations.on_torus

end XuGap.SeaTranslations
