import Su2Thermal.Shift

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxRange.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}
variable {A B : BoxMatrix}

theorem boxRange.from_basis (h : ∀ (d : ℕ) (i : CoverSlot), inCube d i.1 →
    boxVector (d+b) (fun r U => boxRow r.geometry.n i ᵥ* A r U)) : boxRange b A := by
  intro d u hu
  induction hu with
  | basis i hi => exact h d i hi
  | zero =>
    simp only [Pi.zero_apply,Matrix.zero_vecMul]
    exact boxVector.zero
  | add _ _ hg hh =>
    simp only [Pi.add_apply,Matrix.add_vecMul]
    exact hg.add hh
  | smul hc _ hv =>
    simp only [Matrix.vecMul_smul]
    exact boxVector.smul (hc.mono (Nat.le_add_right _ _)) hv

theorem boxRange.mono (h : boxRange d A) (hd : d ≤ b) : boxRange b A :=
  fun {_} {_} hu => (h hu).mono (Nat.add_le_add_left hd _)

theorem boxRange.zero : boxRange d 0 := by
  intro b u hu
  simp only [Pi.zero_apply,Matrix.vecMul_zero]
  exact boxVector.zero

theorem boxRange.one : boxRange d 1 := by
  intro b u hu
  simp only [Pi.one_apply,Matrix.vecMul_one]
  exact hu.mono (Nat.le_add_right _ _)

theorem boxRange.add (h : boxRange d A) (g : boxRange d B) : boxRange d (A+B) := by
  intro b u hu
  simp only [Pi.add_apply,Matrix.vecMul_add]
  exact (h hu).add (g hu)

theorem boxRange.sub (h : boxRange d A) (g : boxRange d B) : boxRange d (A-B) := by
  intro b u hu
  simp only [Pi.sub_apply,Matrix.vecMul_sub]
  exact (h hu).sub (g hu)

theorem boxRange.neg (h : boxRange d A) : boxRange d (-A) := by
  intro b u hu
  simp only [Pi.neg_apply,Matrix.vecMul_neg]
  exact (h hu).neg

theorem boxRange.smul (h : boxRange d A) (z : ℂ) : boxRange d (z • A) := by
  intro b u hu
  convert (h hu).const_smul z using 1
  funext r U i
  simp only [Pi.smul_apply,Matrix.vecMul,dotProduct,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_left_comm z]

theorem boxRange.mul (h : boxRange d A) (g : boxRange b B) : boxRange (d+b) (A*B) := by
  intro i u hu
  rw [← Nat.add_assoc]
  simp only [Pi.mul_apply,← Matrix.vecMul_vecMul]
  exact g (h hu)

theorem boxRange.pow (h : boxRange d A) (k : ℕ) : boxRange (d*k) (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact boxRange.one
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem boxRange.sum {I : Type} (S : Finset I) (D : I → BoxMatrix)
    (h : ∀ i ∈ S, boxRange b (D i)) : boxRange b (∑ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact boxRange.zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxEntries.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}

theorem box_spin_read (x : CoverSite) (c : Fin 3) (z : Fin 4 → ℂ) (j : Slot n) :
    (∑ s, z s • boxRow n (x,s,c)) j =
      if projectSite n x = j.1 ∧ c = j.2.2 then z j.2.1 * liftSign n x else 0 := by
  obtain ⟨y,a,b⟩ := j
  rw [Finset.sum_apply,Finset.sum_eq_single a]
  · simp [boxRow,Pi.single_apply,projectSlot,eq_comm]
  · intro s _ hs
    simp [boxRow,Pi.single_apply,projectSlot,Ne.symm hs]
  · simp

theorem box_color_read (x : CoverSite) (s : Fin 4) (z : Fin 3 → ℂ) (j : Slot n) :
    (∑ c, z c • boxRow n (x,s,c)) j =
      if j.1 = projectSite n x ∧ s = j.2.1 then z j.2.2 * liftSign n x else 0 := by
  obtain ⟨y,a,b⟩ := j
  rw [Finset.sum_apply,Finset.sum_eq_single b]
  · simp [boxRow,Pi.single_apply,projectSlot,eq_comm]
  · intro c _ hc
    simp [boxRow,Pi.single_apply,projectSlot,Ne.symm hc]
  · simp

theorem box_spin (n : Shape) (i : CoverSlot) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    boxRow n i ᵥ* liftSpin M = ∑ s, M i.2.1 s • boxRow n (i.1,s,i.2.2) := by
  funext j
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_spin_read]
  simp only [liftSpin,projectSlot,mul_ite,mul_zero,zero_mul,mul_comm]

theorem box_forward (i : CoverSlot) (U : Config n) (j : Fin 4) :
    boxRow n i ᵥ* shift U j =
      ∑ c, (adjColor (U (projectSite n i.1,j)) i.2.2 c : ℂ) •
        boxRow n (i.1+coverStep j,i.2.1,c) := by
  funext a
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_color_read,
    sign_step,project_advance]
  simp only [shift,projectSlot,mul_ite,mul_zero,zero_mul,mul_assoc,mul_left_comm,mul_comm]

theorem box_backward (i : CoverSlot) (U : Config n) (j : Fin 4) :
    boxRow n i ᵥ* star (shift U j) =
      ∑ c, (adjColor (U (projectSite n (i.1-coverStep j),j)) c i.2.2 : ℂ) •
        boxRow n (i.1-coverStep j,i.2.1,c) := by
  funext a
  have he : projectSite n i.1 = advance a.1 j ↔ a.1 = projectSite n (i.1-coverStep j) := by
    rw [project_retreat]
    constructor
    · intro h
      rw [h,Torus.retreat_advance]
    · intro h
      rw [h,Torus.advance_retreat]
  rw [boxRow,Matrix.single_vecMul,Pi.smul_apply,smul_eq_mul,box_color_read,sign_back,
    Matrix.star_apply]
  simp only [shift,projectSlot,he,show a.2.1 = i.2.1 ↔ i.2.1 = a.2.1 from eq_comm]
  split
  · rename_i ha
    rw [ha.1,star_mul']
    have hs (z : Site n) : star (spinSeam z j) = spinSeam z j := by
      unfold spinSeam
      split <;> simp
    rw [hs]
    simp [mul_assoc,mul_left_comm,mul_comm]
  · simp

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxWilson.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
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
  simp only [h.2 x hx j]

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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxOverlap.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

theorem boxRange.polynomial (k : ℕ) :
    boxRange (1+2*k) (fun _ U => partialOverlap k U) := by
  let W : BoxMatrix := fun _ U => wilsonH U
  let D : BoxMatrix := 1 - (1/256:ℂ) • W^2
  have hw : boxRange 1 W := boxRange.wilson
  have hd : boxRange 2 D := boxRange.one.sub ((hw.pow 2).smul (1/256))
  have hs := boxRange.sum (b:=2*k) (Finset.range k)
    (fun j => (signCoeff j : ℂ) • D^j) (fun j hj =>
      ((hd.pow j).mono (Nat.mul_le_mul_left 2 (Finset.mem_range.mp hj).le)).smul _)
  have hp := (spin gradingSpin).mul ((hw.smul (1/16)).mul hs)
  rw [Nat.zero_add] at hp
  convert (boxRange.one.add hp).smul (1/2) using 1
  funext r U
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.one_apply,Pi.add_apply,Finset.sum_apply,Pi.pow_apply,
    Pi.sub_apply,D,W,partialOverlap,chir,slack]

theorem box_dressed (v : Fin k → BoxVector) (hc : cylinder d c) (hv : ∀ i, boxVector d (v i))
    {A : BoxMatrix} (ha : boxRange b A) :
    boxTest (d+b) (fun r => dressed r (c r) (fun U j => v j r U) (A r)) :=
  boxTest.word _ _ (hc.mono (Nat.le_add_right _ _)) (fun i => ha (hv i))

theorem box_polynomial (v : Fin k → BoxVector) (hc : cylinder d c)
    (hv : ∀ i, boxVector d (v i)) (p : ℕ) :
    boxTest (d+(1+2*p))
      (fun r => dressed r (c r) (fun U j => v j r U) (partialOverlap p)) :=
  box_dressed v hc hv (boxRange.polynomial p)

theorem box_chart_bridge (h : boxTest d X) (z : ℂ)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
        (wick r.geometry.n z (X r U)) =
      wick s.geometry.n z
        (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (X r U)) := by
  rw [h.bridge r s hr hs U V ha]
  exact (h.change z).bridge r s hr hs U V ha

theorem box_pair_bridge (h : boxTest d X) (g : boxTest d Y)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
        (composeChart r (reflected r (X r)) (Y r) U) =
      composeChart s (reflected s (X s)) (Y s) V :=
  (h.reflected_product g).bridge r s hr hs U V ha

end Thermal.Su2Construction
end
end
