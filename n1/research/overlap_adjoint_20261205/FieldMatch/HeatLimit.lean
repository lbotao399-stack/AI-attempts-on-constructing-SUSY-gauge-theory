import HeatVacuum

/-!
# The limit of reflected spectral norms determines the vacuum vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def heatVector (S : JointSpectrum H) (Ω : H) (U : ℝ → ℝ → H →L[ℂ] H)
    (t K : ℝ) : H := S.read (euclidean_wave (Real.exp (-t/2),0)) (U t K Ω)

omit [CompleteSpace H] in
theorem heat_vector_cut {R : ℝ → ℝ → H →L[ℂ] H} (hg : S.cut 0 Ω = Ω)
    (hc : heatCompatible S R) {t d K : ℝ} (ht : 0 ≤ t) (hd : 0 < d) (hk : d ≤ K) :
    S.cut d (heatVector S Ω R t K) = heatVector S Ω R t d := by
  have h := congrArg (fun W : H →L[ℂ] H => W Ω) (hc t ht d K hd hk)
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg hd.le] at h
  rw [heatVector,heatVector,← ContinuousLinearMap.mul_apply,
    ← (S.cut_comm (euclidean_bounded _) d).eq,ContinuousLinearMap.mul_apply,h]

theorem heat_vector_limit (w : ℝ → H)
    (proj : ∀ d K : ℝ, 0 < d → d ≤ K → S.cut d (w K) = w d)
    {a : ℝ} (lim : Tendsto (fun K => ‖w K‖^2) atTop (𝓝 a)) :
    ∃ v : H, ‖v‖^2 = a ∧ ∀ d : ℝ, 0 < d → S.cut d v = w d := by
  let u (j : ℕ) := w (j+1)
  have rise : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have l : Tendsto (fun j => ‖u j‖^2) atTop (𝓝 a) := lim.comp rise
  have sq (i j : ℕ) (hij : i ≤ j) : ‖u j - u i‖^2 = ‖u j‖^2 - ‖u i‖^2 := by
    have k : S.cut (i+1) (u j) = u i := proj _ _ (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hij) _)
    have b : S.cut (i+1) (u i) = u i := proj _ _ (by positivity) le_rfl
    have f := (S.cut_band (i+1)).hermitian (u j) (u i)
    rw [k,b] at f
    rw [norm_sub_sq (𝕜 := ℂ),← f,inner_self_eq_norm_sq]
    ring
  have c : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.1 (l.eventually
      (Ioo_mem_nhds (sub_lt_self a (half_pos (sq_pos_of_pos he)))
        (lt_add_of_pos_right a (half_pos (sq_pos_of_pos he)))))
    refine ⟨n,fun j hj => ?_⟩
    rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) he.le,sq n j hj]
    linarith [(hn n le_rfl).1,(hn j hj).2]
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨v,tendsto_nhds_unique (hv.norm.pow 2) l,fun d hd => ?_⟩
  refine tendsto_nhds_unique (((S.cut d).continuous.tendsto v).comp hv)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [rise.eventually (eventually_ge_atTop d)] with j hj
  exact (proj d _ hd hj).symm

#print axioms XuGap.EnergyUnits.heat_vector_cut
#print axioms XuGap.EnergyUnits.heat_vector_limit

end EnergyUnits
end XuGap
