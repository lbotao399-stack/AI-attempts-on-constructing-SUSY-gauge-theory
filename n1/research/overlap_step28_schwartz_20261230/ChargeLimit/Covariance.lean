import ChargeLimit.CurrentCovariance

/-! Weyl covariance from precisely the target Wightman and
conservation axioms, without a separate charge covariance hypothesis. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Physical
open Frames
variable {T : QuantumTheory} {z y : ℂ}

lemma current_smul (W : Kinematics T) (z y : ℂ) (μ α : Fin 4) (f : Test) (t : ℂ) :
    T.supercurrent z y μ α (t • f) = t • T.supercurrent z y μ α f := by
  have he (l : Paper.Field) : T.field l (t • f) = t • T.field l f :=
    LinearMap.ext fun v => field_smul W l t f v
  simp only [Frames.expand,he,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma shell_sum (W : Kinematics T) (K : Current T) (a : X) (A : Spin) (f F : Test) :
    (∑ μ, K.S μ (tiltDiff a A f μ - partialTest F μ)) =
      K.S 3 f - ∑ μ, K.S μ ((lorentz A 3 μ : ℂ) • tilt a A f) := by
  simp_rw [fun μ => (K.odd μ).sub W (tiltDiff a A f μ) (partialTest F μ)]
  rw [Finset.sum_sub_distrib,K.div,sub_zero]
  unfold tiltDiff
  simp_rw [fun μ => (K.odd μ).sub W (timeSlice μ f) ((lorentz A 3 μ : ℂ) • tilt a A f)]
  rw [Finset.sum_sub_distrib,Finset.sum_eq_single 3]
  · simp [timeSlice]
  · intro μ _ hμ
    rw [timeSlice,if_neg hμ,(K.odd μ).at_zero W]
  · simp

theorem transport_shell (W : Kinematics T) (c : conserved T z y) (a : X)
    (A : Spin) (α : Fin 2) (n : ℕ) (F : Test) :
    source c α n - transported W c a A α n =
      ∑ μ, (direct c α).S μ (tiltDiff a A (standard n) μ - partialTest F μ) := by
  rw [shell_sum W,transported_eq W]
  simp only [direct,current_smul W,row]
  rfl

/-- Transformation of each compact insertion, before taking any
weak charge limits. -/
theorem spin_law (W : Kinematics T) (c : conserved T z y) : SpinLaw W c := by
  intro a A α l f hf
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  obtain ⟨F,hF⟩ := change_of_slice standard a A (max 0 r) (le_max_left _ _)
  filter_upwards [hF] with n hn
  have hs : Swap true (parity l) (source c α n - transported W c a A α n) (T.field l f) := by
    rw [transport_shell W c a A α n F]
    apply Swap.sum
    intro μ _
    apply ((direct c α).odd μ).separated_swap W
    intro x hx u hu
    exact hn μ x hx u ((hr u hu).trans (le_max_right _ _))
  exact LinearMap.ext (hs.of_sub)

theorem LimitPair.weyl {W : SectorBase T} (D : WordCore W)
    {c : conserved T z y} {Q S : Charge T} (p : LimitPair (kinBase W) c Q S)
    (a : X) (A : Spin) (α : Fin 2) (ψ χ : T.domain) (eq : T.poincare a A ψ = χ) :
    T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ :=
  p.covariant D (spin_law (kinBase W) c) a A α ψ χ eq

end ChargeLimit.Physical
