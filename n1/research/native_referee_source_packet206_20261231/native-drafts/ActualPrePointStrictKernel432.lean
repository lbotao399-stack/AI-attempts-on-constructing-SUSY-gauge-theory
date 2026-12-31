import ActualPrePointTensorBump432
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! The actual strict-time kernel uses a finite ordered product
of TWO-SIDED heat rows, residual heat/spatial factors and the
stationary vacuum. The following exact finite formulas provide
the multilinear label row (including nonhomogeneous parity),
and smoothness on each fixed ordered positive-gap chart from
the actual operator-valued spectral factors. No point-field
operator without the two heat ends is postulated. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped Topology ContDiff BigOperators InnerProductSpace
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev BoundedRow (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] := H→L[ℂ] H

def actualVacuumRead (Ω : H) : BoundedRow H→L[ℂ] ℂ :=
  (innerSL ℂ Ω).comp (ContinuousLinearMap.apply ℂ H Ω)

def actualRowRight (A : V→ₗ[ℂ] BoundedRow H) (B : BoundedRow H) :
    V→ₗ[ℂ] BoundedRow H where
  toFun v := A v*B
  map_add' v w := by rw [map_add,add_mul]
  map_smul' a v := by rw [map_smul,smul_mul_assoc]

/-- The finite actual ordered kernel row: after each two-sided
field row attach the positive residual heat/spatial factor;
the final factor may be 1. Order is literal noncommutative. -/
def actualOrderedPointRow {k : ℕ} (Ω : H)
    (A : V→ₗ[ℂ] BoundedRow H) (B : Fin k→BoundedRow H) :
    MultilinearMap ℂ (fun _ : Fin k=>V) ℂ :=
  (actualVacuumRead Ω).toLinearMap.compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ k (BoundedRow H)).compLinearMap
      (fun i=>actualRowRight A (B i)))

theorem actualOrderedPointRow_apply {k : ℕ} (Ω : H)
    (A : V→ₗ[ℂ] BoundedRow H) (B : Fin k→BoundedRow H) (v : Fin k→V) :
    actualOrderedPointRow Ω A B v =
      ⟪Ω,((List.ofFn fun i=>A (v i)*B i).prod) Ω⟫_ℂ := by
  simp [actualOrderedPointRow,actualVacuumRead,actualRowRight,
    MultilinearMap.mkPiAlgebraFin_apply]

/-- Exact parity projection of an arbitrary label, not merely a
homogeneous-word shortcut. -/
def actualParityPart (o : Ops V) (b : Bool) : V→ₗ[ℂ] V :=
  (1/2:ℂ) • (if b then 1-o.par else 1+o.par)

def actualOddInversions {k : ℕ} (σ : Equiv.Perm (Fin k)) (b : Fin k→Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k×Fin k)).filter fun p=>
    p.1<p.2 ∧ σ p.2<σ p.1 ∧ b (σ p.1)=true ∧ b (σ p.2)=true).card

/-- Restore the original test-label order after sorting positions
by their true Euclidean times. All parity parts are summed;
the sign is the exact inversion sign of odd labels only. -/
def actualGradedPointRow {k : ℕ} (o : Ops V) (Ω : H)
    (A : V→ₗ[ℂ] BoundedRow H) (B : Fin k→BoundedRow H)
    (σ : Equiv.Perm (Fin k)) :
    MultilinearMap ℂ (fun _ : Fin k=>V) ℂ :=
  ∑ b : Fin k→Bool, (-1:ℂ)^(actualOddInversions σ b) •
    (((actualOrderedPointRow Ω A B).domDomCongr σ).compLinearMap
      (fun i=>actualParityPart o (b i)))

theorem actualGradedPointRow_apply {k : ℕ} (o : Ops V) (Ω : H)
    (A : V→ₗ[ℂ] BoundedRow H) (B : Fin k→BoundedRow H)
    (σ : Equiv.Perm (Fin k)) (v : Fin k→V) :
    actualGradedPointRow o Ω A B σ v =
      ∑ b : Fin k→Bool,(-1:ℂ)^(actualOddInversions σ b) *
        ⟪Ω,((List.ofFn fun i=>A (actualParityPart o (b (σ i)) (v (σ i)))*B i).prod) Ω⟫_ℂ := by
  simp [actualGradedPointRow,actualOrderedPointRow_apply,smul_eq_mul]

/-- Ordered bounded-row product is smooth on a fixed positive
residual-gap chart when its actual spectral factors are smooth
in operator norm. No change of δ or ordering across the chart. -/
theorem actualOrderedProductSmooth
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s : Set X) (L : List (X→BoundedRow H))
    (hL : ∀ f∈L,ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x=>(L.map fun f=>f x).prod) s := by
  induction L with
  | nil => simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : X=>(1:BoundedRow H)) s)
  | cons f L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (hL f (List.mem_cons_self)).mul
      (ih fun g hg=>hL g (List.mem_cons_of_mem _ hg))

theorem actualOrderedPointRowSmooth {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (Ω : H) (A : V→ₗ[ℂ] BoundedRow H)
    (B : Fin k→X→BoundedRow H) (v : Fin k→V) (s : Set X)
    (hB : ∀ i,ContDiffOn ℝ ∞ (B i) s) :
    ContDiffOn ℝ ∞ (fun x=>actualOrderedPointRow Ω A (fun i=>B i x) v) s := by
  let L := List.ofFn fun i=>fun x=>A (v i)*B i x
  have hL (f : X→BoundedRow H) (hf : f∈L) : ContDiffOn ℝ ∞ f s := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact contDiffOn_const.mul (hB i)
  have hp := actualOrderedProductSmooth s L hL
  have hread : ContDiff ℝ ∞ (actualVacuumRead Ω) :=
    (actualVacuumRead Ω).restrictScalars ℝ |>.contDiff
  have hc := hread.comp_contDiffOn hp
  convert hc using 1
  funext x
  rw [actualOrderedPointRow_apply]
  simp [actualVacuumRead,L,List.map_ofFn]

theorem actualGradedPointRowSmooth {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (o : Ops V) (Ω : H) (A : V→ₗ[ℂ] BoundedRow H)
    (B : Fin k→X→BoundedRow H) (σ : Equiv.Perm (Fin k))
    (v : Fin k→V) (s : Set X)
    (hB : ∀ i,ContDiffOn ℝ ∞ (B i) s) :
    ContDiffOn ℝ ∞ (fun x=>actualGradedPointRow o Ω A (fun i=>B i x) σ v) s := by
  simp only [actualGradedPointRow_apply]
  apply ContDiffOn.sum
  intro b _
  apply contDiffOn_const.mul
  simpa only [actualOrderedPointRow_apply] using
    actualOrderedPointRowSmooth Ω A B
      (fun i=>actualParityPart o (b (σ i)) (v (σ i))) s hB


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualOrderedPointRow_apply
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualGradedPointRow_apply
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualOrderedPointRowSmooth
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualGradedPointRowSmooth
