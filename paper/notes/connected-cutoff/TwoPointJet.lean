import TwoPointTaylor

/-! # The Taylor polynomial matches every derivative through the prescribed order -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 18000
namespace Paper.Occupied.TwoPoint
open Filter LineDeriv
open scoped Topology ContDiff SchwartzMap
noncomputable section

private theorem congr_jet {j : ℕ} (v : Fin j → Sites) {f g : 𝓢(Sites,ℂ)} {x : Sites}
    (h : ⇑f =ᶠ[𝓝 x] ⇑g) : ∂^{v} f x = ∂^{v} g x := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    (h.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]

private theorem near_diagonal {x : Sites} (hx : diff x = 0) :
    ∀ᶠ y in 𝓝 x, ‖diff y‖ < 1 :=
  diff.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simp [hx]))

private theorem vanish {n j : ℕ} (hj : j < n) (v : Fin j → Sites)
    (f : 𝓢(Sites,ℂ)) {x : Sites} (hx : diff x = 0) :
    ∂^{v} (term n f) x = 0 := by
  induction j generalizing n f with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have hc (i : Fin 4) : coord i x = 0 := by
      change (EuclideanSpace.proj i) (diff x) = (0:ℝ)
      rw [hx,map_zero]
    rw [iteratedLineDerivOp_fin_zero,term_succ,value_smul,value_sum]
    simp only [times_apply,hc,zero_smul,Finset.sum_const_zero,smul_zero]
  | succ j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let u := v (Fin.last j)
    have he : ⇑(∂_{u} (term (n+1) f) : 𝓢(Sites,ℂ)) =ᶠ[𝓝 x]
        ⇑(term (n+1) (∂_{tangent u} f) + term n (∂_{u - tangent u} f)) := by
      filter_upwards [near_diagonal hx] with y hy
      exact deriv_term (n+1) f u hy
    rw [iteratedLineDerivOp_succ_right,congr_jet (Fin.init v) he,
      iteratedLineDerivOp_add,value_add,ih (n:=n+1) (by omega),ih (n:=n) (by omega),zero_add]

def poly (m : ℕ) (f : 𝓢(Sites,ℂ)) := ∑ n ∈ Finset.range (m+1), term n f

private theorem deriv_poly (m : ℕ) (f : 𝓢(Sites,ℂ)) (v : Sites) {x : Sites}
    (hx : ‖diff x‖ < 1) :
    ∂_{v} (poly (m+1) f) x = (poly m (∂_{v} f) + term (m+1) (∂_{tangent v} f)) x := by
  have h1 : ∂_{tangent v} f + ∂_{v-tangent v} f = ∂_{v} f := by
    rw [← lineDerivOp_left_add,add_sub_cancel]
  have h2 (g : 𝓢(Sites,ℂ)) :
      (∑ i ∈ Finset.range (m+1+1), prev i g x) = ∑ i ∈ Finset.range (m+1), term i g x := by
    rw [Finset.sum_range_succ']
    simp [prev]
  unfold poly
  rw [lineDerivOp_sum,value_sum]
  simp_rw [deriv_term _ _ _ hx]
  rw [Finset.sum_add_distrib,h2,Finset.sum_range_succ,add_right_comm,
    ← Finset.sum_add_distrib,value_add,value_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← value_add,← map_add,h1]

private theorem value_poly (m : ℕ) (f : 𝓢(Sites,ℂ)) {x : Sites} (hx : diff x = 0) :
    poly m f x = f x := by
  rw [poly,value_sum,Finset.sum_eq_single_of_mem 0 (by simp)]
  · have ht : tangent x = x := by
      have he : x 0 = x 1 := sub_eq_zero.mp hx
      funext i
      fin_cases i
      · exact he.symm
      · rfl
    have h : cutoff (diff x) = 1 :=
      cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,hx,norm_zero]
                                       exact zero_le_one)
    change cutoff (diff x) • f (tangent x) = f x
    rw [h,ht,one_smul]
  · intro i _ hi
    exact vanish (Nat.pos_of_ne_zero hi) Fin.elim0 f hx

theorem jet_poly {j m : ℕ} (hj : j ≤ m) (v : Fin j → Sites)
    (f : 𝓢(Sites,ℂ)) {x : Sites} (hx : diff x = 0) :
    ∂^{v} (poly m f) x = ∂^{v} f x := by
  induction j generalizing m f with
  | zero => exact value_poly m f hx
  | succ j ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let u := v (Fin.last j)
    have he : ⇑(∂_{u} (poly (m+1) f) : 𝓢(Sites,ℂ)) =ᶠ[𝓝 x]
        ⇑(poly m (∂_{u} f) + term (m+1) (∂_{tangent u} f)) := by
      filter_upwards [near_diagonal hx] with y hy
      exact deriv_poly m f u hy
    rw [iteratedLineDerivOp_succ_right v (poly _ _),iteratedLineDerivOp_succ_right v f,
      congr_jet (Fin.init v) he,iteratedLineDerivOp_add,value_add,
      ih (by omega),vanish (by omega) _ _ hx,add_zero]

theorem remainder (m : ℕ) (f : 𝓢(Sites,ℂ)) (x : Sites) (hx : ¬ Function.Injective x)
    (j : ℕ) (hj : j ≤ m) : iteratedFDeriv ℝ j (f - poly m f : 𝓢(Sites,ℂ)) x = 0 := by
  have hd : diff x = 0 := by
    change x 0 - x 1 = 0
    by_contra h
    apply hx
    intro p q hpq
    fin_cases p <;> fin_cases q
    · rfl
    · exact False.elim (h (sub_eq_zero.mpr hpq))
    · exact False.elim (h (sub_eq_zero.mpr hpq.symm))
    · rfl
  apply ContinuousMultilinearMap.ext
  intro v
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,sub_eq_add_neg,
    iteratedLineDerivOp_add,iteratedLineDerivOp_neg,value_add]
  change ∂^{v} f x + -∂^{v} (poly m f) x = 0
  rw [jet_poly hj v f hd,add_neg_cancel]

end
end Paper.Occupied.TwoPoint
