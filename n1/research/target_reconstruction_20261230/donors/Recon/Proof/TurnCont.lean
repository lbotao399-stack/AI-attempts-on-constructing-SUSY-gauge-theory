import Recon.Stmt.Fibres

/-! # Pulled back test functions are continuous in the Lorentz map

`Recon.StTurn.pb_cont`: the map `A ↦ pb A h` is continuous from `SL2` into the Schwartz space. Near a fixed `A`
the seminorms of `h ∘ lorentz A⁻¹` are bounded,
so the difference is small outside a ball; on the ball it is small by continuity and compactness. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology

open Filter GoT Complex

namespace Recon.StTurn

variable {X : Type} [TopologicalSpace X]

/-- The derivatives of `f ∘ L`. -/
theorem iter_comp (f : Test) (L : E4 →L[ℝ] E4) (n : ℕ) (x : E4) :
    iteratedFDeriv ℝ n (fun x => f (L x)) x = (iteratedFDeriv ℝ n f (L x)).compContinuousLinearMap fun _ => L :=
  L.iteratedFDeriv_comp_right (f.smooth ⊤) x (by exact_mod_cast le_top)

/-- Composition with a continuous family of invertible linear maps is continuous into the Schwartz space. -/
theorem cont_comp {L M : X → E4 →L[ℝ] E4} (hL : Continuous L) (hM : Continuous M) (inv : ∀ a x, M a (L a x) = x) (f : Test)
    {F : X → Test} (hF : ∀ a x, F a x = f (L a x)) : Continuous F := by
  have eF (a : X) : (F a : E4 → ℂ) = fun x => f (L a x) := funext (hF a)
  have jc (n : ℕ) : Continuous fun p : X × E4 => iteratedFDeriv ℝ n (F p.1) p.2 := by
    simp only [eF, iter_comp]
    have a : Continuous fun p : X × E4 => iteratedFDeriv ℝ n f (L p.1 p.2) :=
      ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp ((hL.comp continuous_fst).clm_apply continuous_snd)
    have b : Continuous fun p : X × E4 => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => E4) (fun _ : Fin n => E4) ℂ (fun _ => L p.1) :=
      (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => hL.comp continuous_fst)
    exact b.clm_apply a
  refine continuous_iff_continuousAt.mpr fun a₀ => ?_
  refine ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds _ _).mpr fun ⟨k, n⟩ ε ε0 => ?_
  -- a common bound near `a₀`
  set K : ℝ := max (‖L a₀‖ + 1) (‖M a₀‖ + 1)
  have K0 : 0 ≤ K := (by positivity : 0 ≤ ‖L a₀‖ + 1).trans (le_max_left _ _)
  have nL : ∀ᶠ a in 𝓝 a₀, ‖L a‖ ≤ K := (hL.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).mono
    fun a h => h.le.trans (le_max_left _ _)
  have nM : ∀ᶠ a in 𝓝 a₀, ‖M a‖ ≤ K := (hM.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).mono
    fun a h => h.le.trans (le_max_right _ _)
  set C : ℝ := K ^ (k + 1) * K ^ n * SchwartzMap.seminorm ℂ (k + 1) n f
  have C0 : 0 ≤ C := by positivity
  have dec (a : X) (h1 : ‖L a‖ ≤ K) (h2 : ‖M a‖ ≤ K) (x : E4) : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (F a) x‖ ≤ C := by
    rw [eF, iter_comp]
    have i1 : ‖x‖ ≤ K * ‖L a x‖ := by
      conv_lhs => rw [← inv a x]
      exact (M a).le_of_opNorm_le h2 _
    have i2 : ‖(iteratedFDeriv ℝ n f (L a x)).compContinuousLinearMap fun _ => L a‖ ≤ ‖iteratedFDeriv ℝ n f (L a x)‖ * K ^ n := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    calc _ ≤ (K * ‖L a x‖) ^ (k + 1) * (‖iteratedFDeriv ℝ n f (L a x)‖ * K ^ n) := by gcongr
      _ = K ^ (k + 1) * K ^ n * (‖L a x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n f (L a x)‖) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (k + 1) n f (L a x)) (by positivity)
  set r : ℝ := 4 * C / ε + 1
  have r0 : 0 < r := by positivity
  have near : ∀ᶠ a in 𝓝 a₀, ∀ x ∈ Metric.closedBall (0 : E4) r,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (F a) x - iteratedFDeriv ℝ n (F a₀) x‖ < ε / 2 := by
    refine (isCompact_closedBall (0 : E4) r).eventually_forall_of_forall_eventually fun x _ => ?_
    have c : Continuous fun p : X × E4 => ‖p.2‖ ^ k * ‖iteratedFDeriv ℝ n (F p.1) p.2 - iteratedFDeriv ℝ n (F a₀) p.2‖ :=
      (continuous_snd.norm.pow k).mul (((jc n).sub ((jc n).comp (continuous_const.prodMk continuous_snd))).norm)
    exact c.continuousAt.eventually_lt continuousAt_const (by simp [ε0])
  filter_upwards [nL, nM, near] with a h1 h2 h3
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (half_pos ε0).le fun x => ?_) (half_lt_self ε0)
  have e : iteratedFDeriv ℝ n (F a - F a₀ : Test) x = iteratedFDeriv ℝ n (F a) x - iteratedFDeriv ℝ n (F a₀) x :=
    iteratedFDeriv_sub_apply ((F a).smooth n).contDiffAt ((F a₀).smooth n).contDiffAt
  rw [e]
  by_cases hx : ‖x‖ ≤ r
  · exact (h3 x (by simpa using hx)).le
  · have hx : r < ‖x‖ := not_le.mp hx
    have b1 := dec a h1 h2 x
    have b2 := dec a₀ (nL.self_of_nhds) (nM.self_of_nhds) x
    have t := norm_sub_le (iteratedFDeriv ℝ n (F a) x) (iteratedFDeriv ℝ n (F a₀) x)
    set N := ‖iteratedFDeriv ℝ n (F a) x - iteratedFDeriv ℝ n (F a₀) x‖
    have b3 : ‖x‖ * (‖x‖ ^ k * N) ≤ 2 * C := by
      calc _ = ‖x‖ ^ (k + 1) * N := by ring
        _ ≤ ‖x‖ ^ (k + 1) * (‖iteratedFDeriv ℝ n (F a) x‖ + ‖iteratedFDeriv ℝ n (F a₀) x‖) := by gcongr
        _ ≤ _ := by linarith
    have b4 : r * (‖x‖ ^ k * N) ≤ 2 * C := (mul_le_mul_of_nonneg_right hx.le (by positivity)).trans b3
    by_contra h0
    have h4 : ε / 2 < ‖x‖ ^ k * N := not_le.mp h0
    have : r * (ε / 2) < 2 * C := (mul_lt_mul_of_pos_left h4 r0).trans_le b4
    have : r * (ε / 2) = 2 * C + ε / 2 := by simp only [r]; field_simp; ring
    linarith

theorem entry_cont (i j : Fin 2) : Continuous fun A : SL2 => A.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem inv_cont : Continuous fun A : SL2 => A⁻¹ := by
  refine Continuous.subtype_mk (f := fun A : SL2 => (A.1).adjugate) ?_ _
  exact continuous_subtype_val.matrix_adjugate

/-- The Lorentz map as a bounded operator is continuous in `A`. -/
theorem lorentz_cont : Continuous fun A : SL2 => LinearMap.toContinuousLinearMap (lorentz A) := by
  refine continuous_clm_apply.mpr fun x => ?_
  change Continuous fun A : SL2 => lorentz A x
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp (continuous_pi fun μ => ?_)
  have e : Continuous fun A : SL2 => A.1 := continuous_subtype_val
  exact continuous_re.comp (((continuous_const.matrix_mul ((e.matrix_mul continuous_const).matrix_mul
    e.matrix_conjTranspose)).matrix_trace).div_const 2)

/-- `A ↦ pb A h` is continuous into the Schwartz space. -/
theorem pb_cont (h : Test) : Continuous fun A : SL2 => GoT.pb A h :=
  cont_comp (L := fun A => LinearMap.toContinuousLinearMap (lorentz A⁻¹)) (M := fun A => LinearMap.toContinuousLinearMap (lorentz A))
    (lorentz_cont.comp inv_cont) lorentz_cont (fun A x => by have := lorentz_inv A⁻¹ x; rwa [inv_inv] at this) h fun _ _ => rfl

end Recon.StTurn
