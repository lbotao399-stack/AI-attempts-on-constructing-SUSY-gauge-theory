import SelectedSector.Mean

/-! The actual vacuum descends by equalities of scalar readings at
countably many translations. No decomposability of the zero cut is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

theorem Read.flip {x y : H} {u v : ∀ l, K l} (h : Read μ x u y v) :
    Read μ y v x u := by
  have hi : Integrable (fun l => conj ⟪u l,v l⟫_ℂ) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1
  have he : (∫ l, conj ⟪u l,v l⟫_ℂ ∂μ) = conj ⟪x,y⟫_ℂ := by
    rw [integral_conj,h.2]
  simpa only [inner_conj_symm,Read] using And.intro hi he

theorem vacuum_translation (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (Ω : H) (v : ∀ l, K l) (x : FourMomentum) (hΩ : S.cut 0 Ω = Ω)
    (h : Read μ Ω v Ω v)
    (hx : Read μ Ω v (S.U x Ω) (fun l => (T l).U x (v l))) :
    ∀ᵐ l ∂μ, (T l).U x (v l) = v l := by
  have hd : Read μ (S.U x Ω) (fun l => (T l).U x (v l))
      (S.U x Ω) (fun l => (T l).U x (v l)) := by
    simpa only [Read,autocorrelation,neg_add_cancel,JointSpectrum.U_zero,
      ContinuousLinearMap.one_apply] using h
  have hs := ((hd.sub_right hx.flip).sub_left (hx.sub_right h)).norm_sq
  have hz := hs.2
  rw [S.fixed_of_ground hΩ,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hz
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hs.1).mp hz
  filter_upwards [h0] with l hl
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hl))

theorem vacuum_from_means (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (Ω : H) (v : ∀ l, K l) (hΩ : S.cut 0 Ω = Ω) (h : Read μ Ω v Ω v)
    (J : ℕ → Type) [∀ n, Fintype (J n)] (x : ∀ n, J n → FourMomentum) (c : ℕ → ℝ)
    (hc : ∀ n, c n * Fintype.card (J n) = 1)
    (hr : ∀ n i j, Read μ Ω v (S.U (-x n i + x n j) Ω)
      (fun l => (T l).U (-x n i + x n j) (v l)))
    (ht : ∀ l, Tendsto (fun n => c n • ∑ i, (T l).U (x n i) (v l))
      atTop (𝓝 ((T l).cut 0 (v l)))) :
    ∀ᵐ l ∂μ, (T l).cut 0 (v l) = v l := by
  have ha := ae_all_iff.2 (fun n => ae_all_iff.2 (fun i => ae_all_iff.2 (fun j =>
    vacuum_translation S T Ω v (-x n i + x n j) hΩ h (hr n i j))))
  filter_upwards [ha] with l hl
  have en (n : ℕ) : ‖c n • ∑ i, (T l).U (x n i) (v l)‖ = ‖v l‖ := by
    have hne : Nonempty (J n) := by
      apply Fintype.card_pos_iff.mp
      apply Nat.pos_of_ne_zero
      intro hf
      simpa [hf] using hc n
    obtain ⟨i⟩ := hne
    rw [← (T l).unitary (-x n i),← Complex.coe_smul,map_smul,map_sum]
    have he (j : J n) : (T l).U (-x n i) ((T l).U (x n j) (v l)) = v l := by
      simpa only [JointSpectrum.U_add,ContinuousLinearMap.mul_apply] using hl n i j
    simp_rw [he]
    rw [Finset.sum_const,Finset.card_univ,Complex.coe_smul,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hc,one_smul]
  have eqn : ‖(T l).cut 0 (v l)‖ = ‖v l‖ := by
    apply tendsto_nhds_unique (ht l).norm
    simp_rw [en]
    exact tendsto_const_nhds
  have hsq : ‖(T l).cut 0 (v l) - v l‖^2 = 0 := by
    have he := ((T l).cut_band 0).hermitian ((T l).cut 0 (v l)) (v l)
    rw [((T l).cut_band 0).idem] at he
    rw [norm_sub_sq (𝕜:=ℂ),he,inner_self_eq_norm_sq,eqn]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

#print axioms XuGap.SelectedSector.Read.flip
#print axioms XuGap.SelectedSector.vacuum_translation
#print axioms XuGap.SelectedSector.vacuum_from_means
end XuGap.SelectedSector
