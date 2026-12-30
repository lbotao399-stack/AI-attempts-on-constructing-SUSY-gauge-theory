import PhysicalSelection.SeparatedPrice

/-! Transfer a signed diagonal estimate through the ordered limits.
Finite forms need neither positivity nor invertibility. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000

variable {D V H : Type} {l : Filter D} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem reflected_moving_entry
    (Q : D → V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (A : V →ₗ[ℂ] H)
    (read : ∀ x y, Tendsto (fun j => Q j x y) l (𝓝 ⟪A x,A y⟫_ℂ))
    {x : D → V} {v : V} (hx : Tendsto x l (𝓝 v)) :
    Tendsto (fun j => Q j (x j) (x j)) l (𝓝 ⟪A v,A v⟫_ℂ) := by
  let B := Module.finBasis ℂ V
  have e (M : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (z : V) :
      M z z = ∑ i, conj (B.coord i z) * M (B i) z := by
    conv => lhs; arg 1; rw [← B.sum_repr z]
    simp only [map_sum,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,Basis.coord_apply]
  have ev : ⟪A v,A v⟫_ℂ = ∑ i, conj (B.coord i v) * ⟪A (B i),A v⟫_ℂ := by
    conv => lhs; arg 1; rw [← B.sum_repr v]
    simp only [map_sum,map_smul,sum_inner,inner_smul_left,Basis.coord_apply]
  rw [ev]
  refine Tendsto.congr (fun j => (e (Q j) (x j)).symm) ?_
  refine tendsto_finset_sum _ (fun i _ => ?_)
  have hi := ((B.coord i).continuous_of_finiteDimensional.tendsto _).comp hx
  exact (continuous_star.continuousAt.tendsto.comp hi).mul
    (moving_probe (L := fun j => Q j (B i))
      (l := (innerSL ℂ (A (B i))).toLinearMap.comp A) (read (B i)) hx)

/-- Homogenize the affine minimization before passing to any limit.
Only the limiting subtraction block has to be faithful. -/
theorem reflected_price_limit
    (Q : D → (ℂ × V) →ₛₗ[starRingEnd ℂ] (ℂ × V) →ₗ[ℂ] ℂ)
    (Φ : H) (F : V →ₗ[ℂ] H) (faithful : Function.Injective F)
    (read : ∀ x y, Tendsto (fun j => Q j x y) l
      (𝓝 ⟪x.1 • Φ - F x.2,y.1 • Φ - F y.2⟫_ℂ))
    (b : ℝ) (hb : 0 ≤ b)
    (cost : ∃ᶠ j in l, ∃ z, (Q j (1,z) (1,z)).re ≤ b^2) :
    ∃ z, ‖Φ - F z‖ ≤ b := by
  classical
  let A : (ℂ × V) →ₗ[ℂ] H := (LinearMap.id.smulRight Φ).coprod (-F)
  have act (x : ℂ × V) : A x = x.1 • Φ - F x.2 := by
    rw [sub_eq_add_neg]; rfl
  let good (j : D) (z : V) := (Q j (1,z) (1,z)).re ≤ b^2
  let z (j : D) := if h : ∃ v, good j v then h.choose else 0
  have freq : ∃ᶠ j in l, good j (z j) := cost.mono fun j hj => by
    dsimp only [z]
    rw [dif_pos (show ∃ v, good j v from hj)]
    exact Classical.choose_spec hj
  let p := l ⊓ 𝓟 {j | good j (z j)}
  haveI : p.NeBot := frequently_iff_neBot.mp freq
  have price : ∀ᶠ j in p, good j (z j) :=
    (show ∀ᶠ j in 𝓟 {j | good j (z j)}, good j (z j) from
      eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  let x (j : D) : ℂ × V := (1,z j)
  let y (j : D) := (‖x j‖ : ℂ)⁻¹ • x j
  letI := FiniteDimensional.proper ℂ (ℂ × V)
  have hy : ∀ᶠ j in p, y j ∈ Metric.sphere (0 : ℂ × V) 1 := by
    filter_upwards with j
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) (by simp [x])
  obtain ⟨v,hv,lim⟩ := (isCompact_sphere (0 : ℂ × V) 1).exists_mapClusterPt_of_frequently hy.frequently
  let r := comap y (𝓝 v) ⊓ p
  haveI : r.NeBot := neBot_inf_comap_iff_map'.mpr lim.clusterPt.neBot
  have le : r ≤ l := inf_le_right.trans inf_le_left
  have yt : Tendsto y r (𝓝 v) := tendsto_iff_comap.mpr inf_le_left
  have entry := reflected_moving_entry Q A (fun a c => by
    rw [act,act]; exact (read a c).mono_left le) yt
  have bound : (⟪A v,A v⟫_ℂ).re ≤ ‖v.1‖^2 * b^2 := by
    apply le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp entry)
      ((((continuous_fst.tendsto v).comp yt).norm.pow 2).mul_const (b^2))
    filter_upwards [price.filter_mono (show r ≤ p from inf_le_right)] with j hj
    change (Q j (y j) (y j)).re ≤ _
    let a := (‖x j‖ : ℂ)⁻¹
    change (Q j (a • x j) (a • x j)).re ≤ ‖a * (1:ℂ)‖^2 * b^2
    rw [map_smulₛₗ (Q j),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_one]
    exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)
  rw [inner_self_eq_norm_sq_to_K] at bound
  change ((‖A v‖ : ℂ)^2).re ≤ _ at bound
  rw [← Complex.ofReal_pow,Complex.ofReal_re,← mul_pow] at bound
  have bd := le_of_sq_le_sq bound (mul_nonneg (norm_nonneg _) hb)
  rw [act] at bd
  have hn : v.1 ≠ 0 := by
    intro h
    rw [h,zero_smul,zero_sub,norm_neg,norm_zero,zero_mul] at bd
    have hv₂ : v.2 = 0 := faithful ((norm_le_zero_iff.mp bd).trans (map_zero F).symm)
    have ez : v = 0 := Prod.ext h hv₂
    simp [ez,Metric.mem_sphere] at hv
  refine ⟨v.1⁻¹ • v.2,?_⟩
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  rw [map_smul,← norm_smul,smul_sub,
    smul_inv_smul₀ hn]
  exact bd

#print axioms XuGap.NativeSchwartz.reflected_moving_entry
#print axioms XuGap.NativeSchwartz.reflected_price_limit
end XuGap.NativeSchwartz
