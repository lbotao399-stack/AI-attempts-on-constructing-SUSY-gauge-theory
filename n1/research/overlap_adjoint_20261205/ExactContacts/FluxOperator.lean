import ExactContacts.FluxSquare

/-! # The adjoint overlap and the Wilson operator move by the same permutation -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

def permute (d : Fin 4 → ℤ) : Op n ≃ₐ[ℂ] Op n :=
  Matrix.reindexAlgEquiv ℂ ℂ (LatticeMove.translate d).slot.symm

theorem permute_entry (d : Fin 4 → ℤ) (H : Op n) (i j : Slot n) :
    permute d H i j = H ((LatticeMove.translate d).slot i) ((LatticeMove.translate d).slot j) := rfl

theorem permute_one (d : Fin 4 → ℤ) : permute d (1 : Op n) = 1 := by
  ext i j
  simp only [permute_entry,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq]

theorem permute_pow (d : Fin 4 → ℤ) (H : Op n) (j : ℕ) :
    permute d (H ^ j) = permute d H ^ j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,permute_one]
  | succ j ih => rw [pow_succ,pow_succ,map_mul,ih]

theorem permute_star (d : Fin 4 → ℤ) (H : Op n) :
    permute d (star H) = star (permute d H) := by
  ext i j
  rw [permute_entry,Matrix.star_apply,Matrix.star_apply,permute_entry]

theorem permute_spin (d : Fin 4 → ℤ) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    permute d (liftSpin (n:=n) S) = liftSpin S := by
  ext i j
  simp only [permute_entry,liftSpin,Move.slot,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
    Equiv.refl_apply,EmbeddingLike.apply_eq_iff_eq]

theorem permute_shift (d : Fin 4 → ℤ) (A : Config n) (μ : Fin 4) :
    permute d (Magnetic.shift A μ) = Magnetic.shift (move d A) μ := by
  ext i j
  simp only [permute_entry,Magnetic.shift,Move.slot,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,
    Equiv.refl_apply,← (LatticeMove.translate d).step,EmbeddingLike.apply_eq_iff_eq,move_seam,
    adjoint_sign]
  rfl

theorem permute_wilson (d : Fin 4 → ℤ) (A : Config n) :
    permute d (Magnetic.wilsonH A) = Magnetic.wilsonH (move d A) := by
  simp only [Magnetic.wilsonH,Magnetic.wilsonLap,Magnetic.wilsonDiff,chir,map_mul,map_add,map_neg,
    map_sum,permute_one,map_sub,map_smul,permute_spin,permute_star,permute_shift]

theorem permute_series (d : Fin 4 → ℤ) (f : ℕ → Op n) :
    permute d (∑' j, f j) = ∑' j, permute d (f j) :=
  (permute d).toLinearEquiv.toContinuousLinearEquiv.map_tsum (f:=f)

theorem permute_sign (d : Fin 4 → ℤ) (H : Op n) :
    permute d (polarity H) = polarity (permute d H) := by
  simp only [polarity,map_mul,map_smul,permute_series,permute_pow,slack,map_sub,permute_one]

theorem permute_overlap (d : Fin 4 → ℤ) (A : Config n) :
    permute d (Magnetic.overlap A) = Magnetic.overlap (move d A) := by
  simp only [Magnetic.overlap,map_smul,map_add,permute_one,map_mul,chir,permute_spin,
    permute_sign,permute_wilson]

theorem permute_majorana (d : Fin 4 → ℤ) (A : Config n) (m : ℝ) :
    permute d (Magnetic.majorana A m) = Magnetic.majorana (move d A) m := by
  simp only [Magnetic.majorana,Magnetic.massive,charge,map_mul,permute_spin,map_add,map_smul,
    permute_one,permute_overlap]

end ExactContacts.FluxShift
