import BoundaryWords.Precise
import PairedWords.Polarize

/-! Polarization of the real diagonal yields conjugate symmetry on the full space, without assuming a continuum estimate. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {I : Type} [Fintype I]

theorem real_symmetry {M : Matrix I I ℂ} (r : ∀ c, (quadratic c M).im = 0)
    (c d : I → ℂ) : star (PairedWords.cross d c M) = PairedWords.cross c d M := by
  have p := r (fun i => c i + (1 : ℂ) * d i)
  have q := r (fun i => c i + Complex.I * d i)
  rw [polarization] at p q
  simp only [map_one,one_mul,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,
    Complex.add_im,Complex.neg_im,Complex.I_mul_im,r,zero_add,add_zero] at p q
  apply Complex.ext
  · rw [Complex.star_def,Complex.conj_re]
    linarith
  · rw [Complex.star_def,Complex.conj_im]
    linarith

theorem hermitian_of_real {M : Matrix I I ℂ} (h : ∀ c, (quadratic c M).im = 0) :
    M.IsHermitian := by
  let e (k : I) (l : I) := if l = k then (1:ℂ) else 0
  have a (k l : I) : PairedWords.cross (e k) (e l) M = M k l := by
    simp [PairedWords.cross,e,ite_mul,mul_ite]
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,← a,← a i j]
  exact real_symmetry h _ _

theorem physical_hermitian (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∀ᶠ N in atTop, (shiftMatrix D i N μ W).IsHermitian ∧
      ∀ u, 0 ≤ u → ∀ d, (changes D i N μ W u d).IsHermitian := by
  filter_upwards [precise_real p hd hw,changes_real p hd hw] with N h g
  exact ⟨hermitian_of_real h,fun u hu d => hermitian_of_real (g u hu d)⟩

#print axioms BoundaryWords.real_symmetry
#print axioms BoundaryWords.hermitian_of_real
#print axioms BoundaryWords.physical_hermitian

end BoundaryWords
end
