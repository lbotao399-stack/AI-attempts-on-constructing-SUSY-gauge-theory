import ExactContacts.Plane
import ExactContacts.Plus
import LatticeCharacter.Plus
import OrderedIndex.Double

/-!
# Simultaneous admissibility, normalization and chiral alignment

Use the existing two-term mean only on coefficients with reflection
and parity covariance. For an already aligned map it does nothing.
-/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.OneMap LatticeCharacter
open Recon.Quarter OrderedIndex SectorGap.LocalOrder
namespace ExactContacts

variable {tr : Trajectory} {R : Renormalization tr}

theorem half_plane (h : QuarterCovariant R) : QuarterCovariant (halfTurnMean R) := by
  intro ρ σ u V
  funext i N
  apply Finsupp.ext
  intro γ
  let d := γ.map (Equiv.swap ρ σ)
  change (halfTurnMean R).ren i N (lquarter ρ σ V) γ =
    sign σ d • quarter ρ σ ((halfTurnMean R).ren i N V d)
  simp only [halfTurnMean,midpoint_ren,conjugate_ren,label_plane,plane_row h u,map_add,
    map_smul,phase_plane]
  rw [← smul_add,smul_comm]

theorem half_fixed (h : Aligned R) : halfTurnMean R = R := by
  rw [halfTurnMean,conjugate_fixed h,OrderedIndex.midpoint_self]

theorem phase_plus {c : ℂ} {V : Label} (h : V.val = c • classicalZero.mkQ plusRaw) :
    lQuarter V = -V := by
  apply Subtype.ext
  change cQuarter V.val = -V.val
  rw [h,map_smul,cQuarter_mk,plus_raw,map_neg,smul_neg]

theorem half_plus (i N : ℕ) (V : Label) (c : ℂ) (h : lQuarter V = -V)
    (e : R.ren i N V = Finsupp.single [] (c • plusRaw)) :
    (halfTurnMean R).ren i N V = Finsupp.single [] (c • plusRaw) := by
  apply Finsupp.ext
  intro γ
  simp only [halfTurnMean,midpoint_ren,conjugate_ren,h,map_neg,neg_neg,e,Finsupp.neg_apply,
    Finsupp.single_apply]
  split
  · rw [map_smul,plus_raw,smul_neg,neg_neg,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  simp

theorem chosen_plus (i N : ℕ) (V : Label) (c : ℂ)
    (e : R.ren i N V = Finsupp.single [] (c • plusRaw)) :
    (chosen R).ren i N V = Finsupp.single [] (c • plusRaw) := by
  have h : chooseRows plusRaw = plusRaw := choose_fixed (short_le (by decide : 6 ≤ 13)
    LatticeDag.NameList.plusRaw_dim.1)
  apply Finsupp.ext
  intro γ
  rw [chosen_row,e,Finsupp.single_apply]
  split <;> simp [h]

def prepared (R : Renormalization tr) := chosen (halfTurnMean R)

theorem prepared_covariant (h : Covariant R) : Covariant (prepared R) :=
  chosen_covariant _ (mean_covariant h)

theorem prepared_quarter (h : QuarterCovariant R) : QuarterCovariant (prepared R) :=
  chosen_quarter (half_plane h)

theorem prepared_aligned (h : Covariant R) : Aligned (prepared R) :=
  chosen_turn _ ((aligned_iff _).mpr (mean_quarter h))

theorem prepared_fixed (R : Renormalization tr) : chosen (prepared R) = prepared R :=
  chosen_twice _

theorem prepared_twice (h : Covariant R) : prepared (prepared R) = prepared R := by
  change chosen (halfTurnMean (prepared R)) = _
  rw [half_fixed (prepared_aligned h),prepared_fixed]

theorem prepared_plus {c : ℂ} {V : Label} (h : V.val = c • classicalZero.mkQ plusRaw)
    (i N : ℕ) (z : ℂ) (e : R.ren i N V = Finsupp.single [] (z • plusRaw)) :
    (ordinary (prepared R)).ren i N V = Finsupp.single [] (z • plusRaw) :=
  ordinary_plus _ _ _ _ _ (chosen_plus _ _ _ _ (half_plus _ _ _ _ (phase_plus h) e))

end ExactContacts
