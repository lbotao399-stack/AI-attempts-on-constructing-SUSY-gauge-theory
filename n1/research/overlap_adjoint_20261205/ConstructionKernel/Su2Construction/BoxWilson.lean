import Su2Construction.BoxEntries

/-! Radius one for the actual Wilson kernel, simultaneously on every
regulator. Color transport uses the common stored SU(2) links. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}


theorem boxRange.spin (M : Matrix (Fin 4) (Fin 4) ℂ) :
    boxRange 0 (fun _ _ => liftSpin M) := by
  refine boxRange.from_basis fun d i hi => ?_
  let v := fun s => M i.2.1 s • (fun r _ => boxRow r.geometry.n (i.1,s,i.2.2) : BoxVector)
  have hv : ∀ s ∈ Finset.univ, boxVector d (v s) :=
    fun s _ => (boxVector.basis (i.1,s,i.2.2) hi).const_smul _
  rw [Nat.add_zero]
  convert boxVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_spin,Finset.sum_apply,v,Pi.smul_apply]

theorem cylinder.color (hx : inCube d x) (j : Fin 4) (p q : Fin 3) :
    cylinder d (fun r U => (adjColor (U (projectSite r.geometry.n x,j)) p q : ℂ)) := by
  intro r s _ _ U V h
  simp only [h x hx j]

theorem boxRange.forward (j : Fin 4) :
    boxRange 1 (fun _ U => shift U j) := by
  refine boxRange.from_basis fun d i hi => ?_
  let v := fun c (r : FixedRegulator) (U : r.gaugeConfig) =>
    (adjColor (U (projectSite r.geometry.n i.1,j)) i.2.2 c : ℂ) •
      boxRow r.geometry.n (i.1+coverStep j,i.2.1,c)
  have hv : ∀ c ∈ Finset.univ, boxVector (d+1) (v c) :=
    fun c _ => boxVector.smul (cylinder.color (hi.mono d.le_succ) j i.2.2 c)
      (.basis (i.1+coverStep j,i.2.1,c) (hi.add (step_inCube j)))
  convert boxVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_forward,Finset.sum_apply,v]

theorem boxRange.backward (j : Fin 4) :
    boxRange 1 (fun _ U => star (shift U j)) := by
  refine boxRange.from_basis fun d i hi => ?_
  let v := fun c (r : FixedRegulator) (U : r.gaugeConfig) =>
    (adjColor (U (projectSite r.geometry.n (i.1-coverStep j),j)) c i.2.2 : ℂ) •
      boxRow r.geometry.n (i.1-coverStep j,i.2.1,c)
  have hx : inCube (d+1) (i.1-coverStep j) := by
    rw [sub_eq_add_neg]
    exact hi.add (step_inCube j).neg
  have hv : ∀ c ∈ Finset.univ, boxVector (d+1) (v c) :=
    fun c _ => boxVector.smul (cylinder.color hx j c i.2.2)
      (.basis (i.1-coverStep j,i.2.1,c) hx)
  convert boxVector.sum Finset.univ v hv using 1
  funext r U
  simp only [box_backward,Finset.sum_apply,v]

theorem boxRange.wilson :
    boxRange 1 (fun _ U => wilsonH U) := by
  let M : Fin 4 → BoxMatrix :=
    fun j _ U => wilsonLap U j + liftSpin (gammaSpin j) * wilsonDiff U j
  have h (j : Fin 4) : boxRange 1 (M j) := by
    have h₁ := forward j
    have h₂ := backward j
    have hl := (boxRange.one (d:=1)).sub ((h₁.add h₂).smul (1/2))
    have hd := (spin (gammaSpin j)).mul ((h₁.sub h₂).smul (1/2))
    exact hl.add hd
  have hh := (spin gradingSpin).mul
    ((boxRange.one (d:=1)).neg.add (boxRange.sum Finset.univ M (fun j _ => h j)))
  exact hh

end XuGap.Su2Construction
end
