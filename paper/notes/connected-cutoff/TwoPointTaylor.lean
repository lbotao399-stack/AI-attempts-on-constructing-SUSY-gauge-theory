import TwoPointBase

/-! # Exact two-point Taylor reconstruction on diagonal jets -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 18000
namespace Paper.Occupied.TwoPoint
open Filter LineDeriv
open scoped Topology ContDiff SchwartzMap
noncomputable section

def times (i : Fin 4) : 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Sites,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ coord i)

theorem times_apply (i : Fin 4) (f : 𝓢(Sites,ℂ)) (x : Sites) :
    times i f x = coord i x • f x := by
  rw [times,SchwartzMap.smulLeftCLM_apply_apply
    (Function.Complex.hasTemperateGrowth_ofReal.comp (coord i).hasTemperateGrowth)]
  exact Complex.real_smul.symm

theorem times_translate (i : Fin 4) (f : 𝓢(Sites,ℂ)) (v : Space) :
    times i (orbitTranslate (diag v) f) = orbitTranslate (diag v) (times i f) := by
  ext x
  simp only [times_apply,orbitTranslate_apply,map_add,
    show coord i (diag v) = 0 from by
      change EuclideanSpace.proj i (diff (diag v)) = (0:ℝ)
      rw [show diff (diag v) = 0 from sub_self v,map_zero],add_zero]

theorem deriv_times (i : Fin 4) (f : 𝓢(Sites,ℂ)) (v x : Sites) :
    ∂_{v} (times i f) x = coord i v • f x + coord i x • ∂_{v} f x := by
  have he : ⇑(times i f) = (⇑(coord i) • ⇑f) := funext (times_apply i f)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,he,
    ((coord i).hasFDerivAt.smul (f.hasFDerivAt x)).fderiv,add_comm]
  rfl

private theorem deriv_two (u v : Sites) (f : 𝓢(Sites,ℂ)) (x : Sites) :
    ∂_{v} (∂_{u} f) x = fderiv ℝ (fderiv ℝ f) x v u := by
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (SchwartzMap.fderivCLM ℝ Sites ℂ f).differentiableAt
  have he : ⇑(∂_{u} f : 𝓢(Sites,ℂ)) = (ContinuousLinearMap.apply ℝ ℂ u) ∘ fderiv ℝ f := rfl
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,he,
    ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

theorem deriv_comm (u v : Sites) (f : 𝓢(Sites,ℂ)) :
    ∂_{v} (∂_{u} f) = ∂_{u} (∂_{v} f) := by
  apply SchwartzMap.ext
  intro x
  rw [deriv_two,deriv_two]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq v u

theorem value_sum {ι : Type} (s : Finset ι) (g : ι → 𝓢(Sites,ℂ)) (x : Sites) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x :=
  map_sum (AddMonoidHom.mk' (fun f : 𝓢(Sites,ℂ) => f x) (fun _ _ => rfl)) g s

theorem value_smul (a : ℝ) (f : 𝓢(Sites,ℂ)) (x : Sites) :
    (a • f) x = a • f x := rfl

theorem value_add (f g : 𝓢(Sites,ℂ)) (x : Sites) :
    (f+g) x = f x + g x := rfl

theorem real_map (L : 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Sites,ℂ)) (a : ℝ) (f : 𝓢(Sites,ℂ)) :
    L (a • f) = a • L f := (L.restrictScalars ℝ).map_smul _ _

/-- The homogeneous normal Taylor term with a common transverse cutoff. -/
def term : ℕ → 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Sites,ℂ)
  | 0 => lift ∘L trace
  | n+1 => ((n:ℝ)+1)⁻¹ • ∑ i : Fin 4,
      times i ∘L term n ∘L lineDerivOpCLM ℂ 𝓢(Sites,ℂ) (normal i)

def prev : ℕ → 𝓢(Sites,ℂ) →L[ℂ] 𝓢(Sites,ℂ)
  | 0 => 0
  | n+1 => term n

theorem term_succ (n : ℕ) (f : 𝓢(Sites,ℂ)) :
    term (n+1) f = ((n:ℝ)+1)⁻¹ • ∑ i, times i (term n (∂_{normal i} f)) := by
  simp only [term,smul_apply,sum_apply,
    ContinuousLinearMap.comp_apply,lineDerivOpCLM_apply]

private theorem prev_sum (n : ℕ) (f : 𝓢(Sites,ℂ)) (x : Sites) :
    ∑ i, coord i x • prev n (∂_{normal i} f) x = (n:ℝ) • term n f x := by
  cases n with
  | zero => simp [prev]
  | succ n =>
    rw [term_succ,value_smul,Nat.cast_succ,smul_inv_smul₀ (by positivity : (n:ℝ)+1 ≠ 0),
      value_sum]
    simp only [prev,times_apply]

private theorem split_sum (v : Sites) (n : ℕ) (f : 𝓢(Sites,ℂ)) (x : Sites) :
    ∑ i, coord i v • term n (∂_{normal i} f) x = term n (∂_{v - tangent v} f) x := by
  rw [← split_normal v,lineDerivOp_left_sum,map_sum,value_sum]
  simp only [lineDerivOp_left_smul,real_map,value_smul]

private theorem term_base_near (f : 𝓢(Sites,ℂ)) {x : Sites} (hx : ‖diff x‖ < 1) :
    ⇑(term 0 f) =ᶠ[𝓝 x] ⇑f ∘ tangent := by
  filter_upwards [diff.continuous.norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have ho : cutoff (diff y) = 1 :=
    cutoff.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_of_lt hy)
  change cutoff (diff y) • f (tangent y) = f (tangent y)
  rw [ho,one_smul]

theorem deriv_term (n : ℕ) (f : 𝓢(Sites,ℂ)) (v : Sites) {x : Sites}
    (hx : ‖diff x‖ < 1) :
    ∂_{v} (term n f) x =
      term n (∂_{tangent v} f) x + prev n (∂_{v - tangent v} f) x := by
  induction n generalizing f with
  | zero =>
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,(term_base_near f hx).fderiv_eq,
      ((f.hasFDerivAt (tangent x)).comp x tangent.hasFDerivAt).fderiv,
      (term_base_near (∂_{tangent v} f) hx).eq_of_nhds]
    change _ = _ + (0:ℂ)
    rw [add_zero]
    rfl
  | succ n ih =>
    rw [term_succ,lineDerivOp_smul,lineDerivOp_sum,value_smul,value_sum]
    simp_rw [deriv_times,ih,deriv_comm _ (tangent v),deriv_comm _ (v - tangent v),smul_add]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,split_sum,prev_sum,
      term_succ n (∂_{tangent v} f),value_smul _ (∑ i, times i (term n (∂_{normal i} (∂_{tangent v} f)))) x,
      value_sum]
    simp only [prev,times_apply]
    have hp : (n:ℝ)+1 ≠ 0 := by positivity
    generalize term n (∂_{v - tangent v} f) x = a
    generalize (∑ i, coord i x • term n (∂_{normal i} (∂_{tangent v} f)) x) = c
    rw [show a + (c + (n:ℝ) • a) = c + ((n:ℝ)+1) • a by rw [add_smul,one_smul]; abel,
      smul_add,inv_smul_smul₀ hp]

end
end Paper.Occupied.TwoPoint
