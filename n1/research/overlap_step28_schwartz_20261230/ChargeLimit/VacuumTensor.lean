import ChargeLimit.Tensor

/-! Step 30 normalization in the vacuum sector. Only the upper Weyl
block enters. We determine the response with its *complex phase* at
every compact test, not just its trace on a single time slice. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Physical.Cells
variable {T : QuantumTheory} {z y : ℂ} {e : ℝ}

lemma value_real (V : Kinematics T) (P : Paired T) :
    star (responseValue V (P.left (standard 11)) (P.right (tile standard))) =
      responseValue V (P.left (standard 11)) (P.right (tile standard)) :=
  reference_real V P

theorem temporal_real (V : Kinematics T) (z y : ℂ) (α : Fin 2) :
    star (tensor V z y 3 α α) = tensor V z y 3 α α := by
  have he := value_real V (currents V z y α)
  rw [currents_left,currents_right] at he
  simp only [tensor,Matrix.of_apply,coefficient]
  exact he

theorem temporal_trace (V : Kinematics T) (z y : ℂ) :
    trace V z y = (tensor V z y 3 0 0).re + (tensor V z y 3 1 1).re := by
  rw [← diagonal_sum,Fin.sum_univ_two]
  simp only [tensor,Matrix.of_apply]

theorem temporal_value (W : IsWightman T) (c : conserved T z y)
    (he : VacuumEnergy (kin W) z y e) : tensor (kin W) z y 3 0 0 = 2 * (e:ℂ) := by
  have hr := Complex.conj_eq_iff_re.mp (temporal_real (kin W) z y 0)
  have hd := congrArg (fun U : Frames.Pauli.M => U 1 1)
    (Frames.Pauli.time_scalar (tensor_covariant W c))
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hd
  have ht := (energy_iff W c).mp he
  rw [temporal_trace,hd] at ht
  have hx : (tensor (kin W) z y 3 0 0).re = 2 * e := by linarith only [ht]
  rw [hx,Complex.ofReal_mul,Complex.ofReal_ofNat] at hr
  exact hr.symm

theorem tensor_eq (W : IsWightman T) (c : conserved T z y)
    (he : VacuumEnergy (kin W) z y e) (μ : Fin 4) :
    tensor (kin W) z y μ = (2 * (e:ℂ)) • sigma μ := by
  rw [Frames.Pauli.unique (tensor_covariant W c) μ,temporal_value W c he]

theorem vacuum_response (W : IsWightman T) (c : conserved T z y)
    (he : VacuumEnergy (kin W) z y e) (h : Profile)
    (α β : Fin 2) (μ : Fin 4) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, anti (kin W) ((direct c α).J h n)
        (currentStar T z y μ (Fin.castAdd 2 β) f) =
      star (∫ x, f x) * (2 * (e:ℂ) * sigma μ α β) := by
  have hc := congrArg (fun U : Frames.Pauli.M => U α β) (tensor_eq W c he μ)
  simp only [tensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul] at hc
  filter_upwards [response W c h α μ (Fin.castAdd 2 β) hf] with n hn
  rw [hn,hc]

/-- One *complex* diagonal insertion suffices for both charges. -/
theorem one_entry (W : IsWightman T) (D : WordDomain W) (c : conserved T z y) :
    (∃! p : Charge T × Charge T, LimitPair (kin W) c p.1 p.2) ↔
      tensor (kin W) z y 3 0 0 = 0 := by
  obtain ⟨e,he,_⟩ := energy_unique W c
  rw [energy_criterion W D c he,temporal_value W c he]
  simp

end ChargeLimit.Physical.Cells
