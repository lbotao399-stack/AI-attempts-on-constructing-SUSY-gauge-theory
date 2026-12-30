import SchwartzKernel.Compact
import SchwartzKernel.Local
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A linear functional that vanishes on functions with small support vanishes -/

noncomputable section

open scoped ContDiff SchwartzMap Topology Manifold
open MeasureTheory Filter Metric

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem zero_of_small {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) {ℓ : 𝓢(V, ℂ) → ℂ}
    (lin : ∀ (c : ℂ) (f f' : 𝓢(V, ℂ)), tsupport f ⊆ K → tsupport f' ⊆ K → ℓ (c • f + f') = c * ℓ f + ℓ f')
    (small : ∀ x ∈ K, ∀ f : 𝓢(V, ℂ), tsupport f ⊆ K → tsupport f ⊆ closedBall x r → ℓ f = 0) (f : 𝓢(V, ℂ))
    (hf : tsupport f ⊆ K) : ℓ f = 0 := by
  obtain ⟨t, tK, ft, cov⟩ := hK.finite_cover_balls hr
  haveI := ft.fintype
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) hK.isClosed (fun i : t => ball (i : V) r)
    (fun _ => isOpen_ball) (cov.trans (by rw [Set.biUnion_eq_iUnion]))
  have cf : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hf
  have sm (i : t) : ContDiff ℝ ∞ fun x => ((φ i x : ℝ) : ℂ) * f x :=
    (Complex.ofRealCLM.contDiff.comp (φ i).contMDiff.contDiff).mul (f.smooth ⊤)
  have sc (i : t) : HasCompactSupport fun x => ((φ i x : ℝ) : ℂ) * f x := cf.mul_left (f := fun x => ((φ i x : ℝ) : ℂ))
  let F : t → 𝓢(V, ℂ) := fun i => ofCompact _ (sm i) (sc i)
  have FK (i : t) : tsupport (F i) ⊆ K :=
    (closure_mono fun x hx => right_ne_zero_of_mul (a := ((φ i x : ℝ) : ℂ)) hx).trans hf
  have Fb (i : t) : tsupport (F i) ⊆ closedBall (i : V) r := by
    refine (closure_mono fun x hx => ?_).trans ((hφ i).trans ball_subset_closedBall)
    intro h0
    refine hx ?_
    change ((φ i x : ℝ) : ℂ) * f x = 0
    rw [show φ i x = 0 from h0, Complex.ofReal_zero, zero_mul]
  have l0 : ℓ 0 = 0 := by simpa using lin 1 0 0 (tsupport_zero_sub K) (tsupport_zero_sub K)
  have sum (s : Finset t) : tsupport (∑ i ∈ s, F i : 𝓢(V, ℂ)) ⊆ K ∧ ℓ (∑ i ∈ s, F i) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨tsupport_zero_sub K, l0⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine ⟨(suppIn K hK.isClosed).add_mem (FK i) ih.1, ?_⟩
      have := lin 1 (F i) (∑ i ∈ s, F i) (FK i) ih.1
      rw [one_smul] at this
      rw [this, ih.2, small i (tK i.2) (F i) (FK i) (Fb i), mul_zero, add_zero]
  have e : f = ∑ i, F i := by
    ext x
    have ap : (∑ i, F i : 𝓢(V, ℂ)) x = ∑ i, F i x := by
      have : ∀ s : Finset t, (∑ i ∈ s, F i : 𝓢(V, ℂ)) x = ∑ i ∈ s, F i x := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, SchwartzMap.add_apply, ih]
      exact this _
    rw [ap]
    change f x = ∑ i, ((φ i x : ℝ) : ℂ) * f x
    by_cases hx : x ∈ K
    · have := φ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at this
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, this, Complex.ofReal_one, one_mul]
    · have : f x = 0 := image_eq_zero_of_nmem_tsupport fun q => hx (hf q)
      simp [this]
  rw [e]
  exact (sum Finset.univ).2

end SchwartzKernel
