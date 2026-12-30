import B7OriginalActualWeightedGram432

open Matrix Equiv
open scoped BigOperators
noncomputable section

namespace OriginalActualPairedGram432
open scoped Matrix BigOperators ComplexOrder
open Matrix Equiv U08Rect
noncomputable section
variable {r m:ℕ}

def modeRepresentative (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):Fin r↪Fin m:=
  Classical.choose (actual_modeCoeff (fun _=>1) (0:Matrix (PIndex m) (PIndex r) ℂ) A.property)

theorem actualModeRepresentativeKey (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    A.val=embeddingKey (modeRepresentative A):=
  (Classical.choose_spec (actual_modeCoeff (fun _=>1) (0:Matrix (PIndex m) (PIndex r) ℂ) A.property)).1

def modeD (W:QRows m r)(A:Finset (PIndex m)):ℝ:=
  (modeCoeff (fun _=>1) (W.map star) A).re

def modeMoment (w:Fin m→ℝ)(A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):ℝ:=
  ∏ i:Fin r,w (modeRepresentative A i)

theorem actualModeRepresentativeCoeff (W:QRows m r)(w:Fin m→ℝ)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeCoeff (fun i=>(w i:ℂ)) (W.map star) A.val=
      det (restrictedMatrix (modeRepresentative A) (W.map star))* (modeMoment w A:ℂ):=by
  rw [actualModeRepresentativeKey A,modeCoeff,← modeFiber_key]
  unfold fiberTerm
  rw [normalized_modeFiber_coeff]
  unfold modeMoment
  push_cast
  rfl

theorem actualModeDNonneg (W:QRows m r)(hW:QRect W)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    0 ≤ modeD W A.val:=by
  have h:=actualWeightedModeCoefficientNonneg W (fun _=>1) hW (fun _=>zero_le_one) A.property
  exact (Complex.nonneg_iff.mp (by simpa using h)).1

theorem actualModeMomentOne
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeMoment (fun _=>1) A=1:=by simp [modeMoment]

theorem actualModeMomentSquare (w:Fin m→ℝ)
    (A:{A:Finset (PIndex m)// A∈actualKeys (ι:=Fin r) (κ:=Fin m)}):
    modeMoment (fun i=>w i^2) A=(modeMoment w A)^2:=by
  simp [modeMoment,pow_two,Finset.prod_mul_distrib]

theorem actualModeMomentWeightedPf (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    (pairedPf (weightedGram W w*Jstd r)).re=
      ∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin m)).attach,modeD W A.val*modeMoment w A:=by
  rw [actualWeightedGramModeSum W w hW]
  rw [Complex.re_sum]
  rw [←Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro A _
  rw [actualModeRepresentativeCoeff W w A]
  unfold modeD
  have hh:=actualModeRepresentativeCoeff W (fun _=>1) A
  rw [actualModeMomentOne,Complex.ofReal_one,mul_one] at hh
  rw [hh]
  simp [Complex.mul_re]

theorem actualWeightedGramMomentInterpolation (W:QRows m r)(w:Fin m→ℝ)(hW:QRect W):
    (pairedPf (weightedGram W w*Jstd r)).re^2 ≤
      (pairedPf (weightedGram W (fun _=>1)*Jstd r)).re*
      (pairedPf (weightedGram W (fun i=>w i^2)*Jstd r)).re:=by
  rw [actualModeMomentWeightedPf W w hW,actualModeMomentWeightedPf W _ hW,actualModeMomentWeightedPf W _ hW]
  simp_rw [actualModeMomentOne,mul_one,actualModeMomentSquare]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro A _
    exact actualModeDNonneg W hW A
  · intro A _
    exact mul_nonneg (actualModeDNonneg W hW A) (sq_nonneg _)
  · intro A _
    ring_nf
    exact le_rfl

end
end OriginalActualPairedGram432

