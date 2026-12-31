import ChargeCalibration.LatticeTrace

/-!
# The scalar stress polynomial on both boundary conditions

Only the trace of the common stencil occurs in the energy identity.
A single raw polynomial of canonical dimension at most four suffices.
The diagonal embedding is bookkeeping for this trace. It gives no
assertion about the other components of a local tensor.
-/

noncomputable section
open LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.FiniteCell

abbrev Scalar := ↥(polyDim 8)

def total (t : Stencil) : Scalar :=
  ⟨∑ μ, t.T μ μ, Submodule.sum_mem _ fun μ _ => t.dim μ μ⟩

def standard (Q : Scalar) : Stencil where
  T μ ν := if μ = ν then (1/4 : ℂ) • (Q : Raw) else 0
  dim μ ν := by
    split_ifs
    · exact (polyDim 8).smul_mem _ Q.property
    exact (polyDim 8).zero_mem
  x := -slopeFactor
  scalar := 0

theorem total_standard (Q : Scalar) : total (standard Q) = Q := by
  apply Subtype.ext
  change ∑ μ, (standard Q).T μ μ = (Q : Raw)
  simp only [Fin.sum_univ_four,standard,if_true,← add_smul]
  norm_num

theorem add_read {n : ℕ} [NeZero n] (F : Law n) (a β : ℝ) (U V : Raw) :
    readField F a β (U+V) = readField F a β U + readField F a β V := by
  have h : oneProfile F a (U+V) = oneProfile F a U + oneProfile F a V := by
    funext z
    simp only [oneProfile,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,map_add,smul_add,
      Finset.sum_add_distrib]
  rw [readField,readField,readField,h,value_add _ _ (one_good _ _ _) (one_good _ _ _),add_div]

theorem total_read (tr : Trajectory) (i N : ℕ) (t : Stencil) :
    stressDifference tr i N (total t) = ∑ μ, stressDifference tr i N (t.T μ μ) := by
  change stressDifference tr i N (∑ μ, t.T μ μ) = _
  simp only [Fin.sum_univ_four,stressDifference,add_read,mul_add]
  ring

def contrast (f : CouplingFamily) (x : ℝ) (i N : ℕ) (t : Stencil) :=
  (measurements f x i N t).errP - rat (f.tr x) i N * (measurements f x i N t).errA

variable (f : CouplingFamily) (x : ℝ) (i N : ℕ)

theorem split (t : Stencil) :
    -speed f x i N * sample (f.tr x) i N =
      t.x * stressDifference (f.tr x) i N (total t) + contrast f x i N t := by
  have h := cancel_scalar (measure_both f x i N t)
  rw [diagonal_sum] at h
  rw [total_read]
  exact h

/-- Exact finite identity. Even the bare speed need not converge.
No bound on the common scalar, or on either ensemble alone, occurs. -/
theorem recenter (t : Stencil) :
    contrast f x i N (standard (total t)) =
      (t.x + slopeFactor) * stressDifference (f.tr x) i N (total t) + contrast f x i N t := by
  have v := (split f x i N (standard (total t))).symm.trans (split f x i N t)
  rw [total_standard,show (standard (total t)).x = -slopeFactor from rfl] at v
  linarith only [v]

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.total_standard
#print axioms SectorGap.FiniteCell.add_read
#print axioms SectorGap.FiniteCell.total_read
#print axioms SectorGap.FiniteCell.split
#print axioms SectorGap.FiniteCell.recenter
