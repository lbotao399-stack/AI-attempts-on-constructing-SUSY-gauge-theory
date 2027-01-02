import SelectedSector.WardBound

/-! Recover the actual charge and rotation defects from scalar
measurements. Moving rows need converge only on fixed vectors. -/
noncomputable section
open Set Filter Topology
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [AddCommGroup Y] [Module ℂ Y]

variable {α : Type} {l : Filter α}

theorem rows_converge (u : α → E →L[ℂ] F) (v : E →L[ℂ] F)
    (h : ∀ x, Tendsto (fun t => u t x) l (𝓝 (v x))) : Tendsto u l (𝓝 v) := by
  let B := Module.finBasis ℂ E
  let p := fun i => LinearMap.toContinuousLinearMap (B.coord i)
  let L := fun i => ContinuousLinearMap.smulRightL ℂ E F (p i)
  have he (D : E →L[ℂ] F) : (∑ i, L i (D (B i))) = D := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.sum_apply]
    change (∑ i, B.repr x i • D (B i)) = _
    simp_rw [←map_smul]
    rw [←map_sum,B.sum_repr]
  have hl := tendsto_finset_sum Finset.univ
    (fun i _ => ((L i).continuous.tendsto _).comp (h (B i)))
  simpa only [Function.comp_def,he] using hl

theorem recover (u : α → E →L[ℂ] F) (v : E →L[ℂ] F)
    (h : ∀ x, Tendsto (fun t => u t x) l (𝓝 (v x))) (hv : Function.Injective v)
    (d : α → E) (he : Tendsto (fun t => u t (d t)) l (𝓝 0)) :
    Tendsto d l (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := charge_bound v.toLinearMap (LinearMap.id (R:=ℂ) (M:=E))
    (fun x hx => hv (hx.trans (map_zero v).symm))
  have hg : Tendsto (fun t => K * ‖v - u t‖) l (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (tendsto_const_nhds (x:=v) |>.sub (rows_converge u v h)).norm.const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (d t)) _
    (show Tendsto (fun t => (2*K)*‖u t (d t)‖) l (𝓝 0) by
      simpa only [norm_zero,mul_zero] using he.norm.const_mul (2*K))
  filter_upwards [hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht
  have hh : ‖v (d t)‖ ≤ ‖u t (d t)‖ + ‖v - u t‖ * ‖d t‖ := by
    have hk := (v - u t).le_opNorm (d t)
    rw [ContinuousLinearMap.sub_apply] at hk
    linarith [norm_sub_norm_le (v (d t)) (u t (d t))]
  have hd : ‖d t‖ ≤ K * ‖v (d t)‖ := hb (d t)
  nlinarith only [hd,mul_le_mul_of_nonneg_left hh hK,
    mul_le_mul_of_nonneg_right ht.le (norm_nonneg (d t))]

structure Tests (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (l : Filter α) where
  count : ℕ
  row : α → E →L[ℂ] (Fin count → ℂ)
  limit : E →L[ℂ] (Fin count → ℂ)
  fixed : ∀ x i, Tendsto (fun t => row t x i) l (𝓝 (limit x i))
  separates : Function.Injective limit

variable (A : Tests E l)

theorem Tests.zero (x : α → E)
    (h : ∀ i, Tendsto (fun t => A.row t (x t) i) l (𝓝 0)) :
    Tendsto x l (𝓝 0) :=
  recover A.row A.limit (fun v => tendsto_pi_nhds.mpr (A.fixed v))
    A.separates x (tendsto_pi_nhds.mpr h)

theorem Tests.compare (x y : α → E) (r : α → Fin A.count → ℂ)
    (hx : ∀ i, Tendsto (fun t => r t i - A.row t (x t) i) l (𝓝 0))
    (hy : ∀ i, Tendsto (fun t => r t i - A.row t (y t) i) l (𝓝 0)) :
    Tendsto (fun t => x t - y t) l (𝓝 0) := by
  apply A.zero
  intro i
  simpa only [map_sub,Pi.sub_apply,sub_sub_sub_cancel_left,sub_zero] using
    (hy i).sub (hx i)

#print axioms XuGap.SelectedSector.rows_converge
#print axioms XuGap.SelectedSector.recover
#print axioms XuGap.SelectedSector.Tests
#print axioms XuGap.SelectedSector.Tests.zero
#print axioms XuGap.SelectedSector.Tests.compare
end XuGap.SelectedSector
