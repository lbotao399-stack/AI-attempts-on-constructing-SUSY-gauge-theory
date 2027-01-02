import Su2Spatial.CellRange

/-! Repeat the spin and directed link steps of Su2Thermal.WilsonRange in the stronger four-dimensional support class. The original seam signs and matrix entries are unchanged. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellRange.spin (M : Matrix (Fin 4) (Fin 4) ℂ) :
    cellRange 0 (fun _ _ => liftSpin M) := by
  refine cellRange.from_basis fun d i hi => ?_
  let v := fun s => M i.2.1 s • (fun r _ => boxRow r.geometry.n (i.1,s,i.2.2) : BoxVector)
  have hv : ∀ s ∈ Finset.univ, cellVector d (v s) :=
    fun s _ => (cellVector.basis (i.1,s,i.2.2) hi).const_smul _
  rw [Nat.add_zero]
  convert cellVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_spin,Finset.sum_apply,v,Pi.smul_apply]

theorem cellRange.forward (j : Fin 4) :
    cellRange 1 (fun _ U => shift U j) := by
  refine cellRange.from_basis fun d i hi => ?_
  let v := fun c (r : FixedRegulator) (U : r.gaugeConfig) =>
    (adjColor (U (projectSite r.geometry.n i.1,j)) i.2.2 c : ℂ) •
      boxRow r.geometry.n (i.1+coverStep j,i.2.1,c)
  have hv : ∀ c ∈ Finset.univ, cellVector (d+1) (v c) :=
    fun c _ => cellVector.smul (cellCoefficient.color (hi.mono d.le_succ) j i.2.2 c)
      (.basis (i.1+coverStep j,i.2.1,c) (hi.add (inCell.step j)))
  convert cellVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_forward,Finset.sum_apply,v]

theorem cellRange.backward (j : Fin 4) :
    cellRange 1 (fun _ U => star (shift U j)) := by
  refine cellRange.from_basis fun d i hi => ?_
  let v := fun c (r : FixedRegulator) (U : r.gaugeConfig) =>
    (adjColor (U (projectSite r.geometry.n (i.1-coverStep j),j)) c i.2.2 : ℂ) •
      boxRow r.geometry.n (i.1-coverStep j,i.2.1,c)
  have hx : inCell (d+1) (i.1-coverStep j) := by
    rw [sub_eq_add_neg]
    exact hi.add (inCell.step j).neg
  have hv : ∀ c ∈ Finset.univ, cellVector (d+1) (v c) :=
    fun c _ => cellVector.smul (cellCoefficient.color hx j c i.2.2)
      (.basis (i.1-coverStep j,i.2.1,c) hx)
  convert cellVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_backward,Finset.sum_apply,v]

theorem cellRange.wilson :
    cellRange 1 (fun _ U => wilsonH U) := by
  let M : Fin 4 → BoxMatrix :=
    fun j _ U => wilsonLap U j + liftSpin (gammaSpin j) * wilsonDiff U j
  have h (j : Fin 4) : cellRange 1 (M j) := by
    have h₁ := forward j
    have h₂ := backward j
    have hl := (cellRange.one (d:=1)).sub ((h₁.add h₂).smul (1/2))
    have hd := (spin (gammaSpin j)).mul ((h₁.sub h₂).smul (1/2))
    exact hl.add hd
  have hh := (spin gradingSpin).mul
    ((cellRange.one (d:=1)).neg.add (cellRange.sum Finset.univ M (fun j _ => h j)))
  exact hh

theorem cellRange.polynomial (k : ℕ) :
    cellRange (1+2*k) (fun _ U => partialOverlap k U) := by
  let W : BoxMatrix := fun _ U => wilsonH U
  let D : BoxMatrix := 1 - (1/256:ℂ) • W^2
  have hw : cellRange 1 W := cellRange.wilson
  have hd : cellRange 2 D := cellRange.one.sub ((hw.pow 2).smul (1/256))
  have hs := cellRange.sum (b:=2*k) (Finset.range k)
    (fun j => (signCoeff j : ℂ) • D^j) (fun j hj =>
      ((hd.pow j).mono (Nat.mul_le_mul_left 2 (Finset.mem_range.mp hj).le)).smul _)
  have hp := (spin gradingSpin).mul ((hw.smul (1/16)).mul hs)
  rw [Nat.zero_add] at hp
  convert (cellRange.one.add hp).smul (1/2) using 1
  funext r U
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.one_apply,Pi.add_apply,Finset.sum_apply,Pi.pow_apply,
    Pi.sub_apply,D,W,partialOverlap,chir,slack]

end Thermal.Su2Construction
end
