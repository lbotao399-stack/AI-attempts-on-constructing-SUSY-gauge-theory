import ExactContacts.ContactRead
import ExactContacts.ScaledStripe
import PairedWords.GaugeHop

/-!
# The scalar obstruction survives every ordinary change of local frame
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open TwistedVacuum (gauge)
open PairedWords (gauge_clover gauge_path)

theorem plaquette_trace (f : Site n → SU2) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    traceReal (plaquette (gauge ∅ f U) x μ ν) = traceReal (plaquette U x μ ν) := by
  rw [←first_leaf_plaquette,←first_leaf_plaquette]
  change traceReal (LatticeMove.leaf (gauge ∅ f U) x (μ,true) (ν,true)) =
    traceReal (LatticeMove.leaf U x (μ,true) (ν,true))
  rw [gauge_path,traceReal,Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul]
  rfl

theorem framed_four (f : Site n → SU2) (U : Config n) (x : Site n) :
    fourFaces (gauge ∅ f U) x 0 1 = fourFaces U x 0 1 := by
  simp only [fourFaces,face,plaquette_trace]

theorem framed_zero (he : Even n) (f : Site n → SU2) (u : SU2) (ds : List (Fin 4))
    (μ ν : Fin 4) (x : Site n) (i : Fin 3) :
    jet (gauge ∅ f (alternating n u)) ds μ ν x i = 0 := by
  induction ds generalizing x i with
  | nil => simp [jet,curvatureCoord,gauge_clover,stripe_clover he,traceReal]
  | cons ρ ds ih =>
    change colorDiff _ ρ (jet _ ds μ ν) x i = 0
    simp [colorDiff,ih]

theorem scalar_frame (he : Even n) (f : Site n → SU2) (u : SU2) (a : ℝ) (x : Site n)
    (P : Raw) : scalarPart (polyAt a (gauge ∅ f (alternating n u)) x P) = scalarPart P := by
  suffices h : scalarPart.comp (polyAt a (gauge ∅ f (alternating n u)) x) = scalarPart from
    DFunLike.congr_fun h P
  apply FreeAlgebra.hom_ext
  funext p
  rw [Function.comp_apply,AlgHom.comp_apply,polyAt,FreeAlgebra.lift_ι_apply,map_smul,
    Function.comp_apply,scalar_letter]
  rcases p with ⟨(_|_),_⟩
  · have e := framed_zero he f u
    unfold jet at e
    simp only [factorAt,e,map_zero,smul_zero]
  simp only [factorAt,LatticeGap.row,map_sum,map_smul,scalar_letter,smul_zero,Finset.sum_const_zero]

theorem framed_defect (hn : 4 ≤ n) (he : Even n) (ha : 0 < a) (f : Site n → SU2) (u : SU2)
    (x : Site n) (P : Raw) (z : ℂ) :
    defect a x P z (gauge ∅ f (alternating n u)) = defect a x P z (alternating n u) := by
  rw [read_formula hn ha,read_formula hn ha,framed_four]
  simp only [scalar_frame he,scalar_stripe he]

end ExactContacts.Fluctuation
