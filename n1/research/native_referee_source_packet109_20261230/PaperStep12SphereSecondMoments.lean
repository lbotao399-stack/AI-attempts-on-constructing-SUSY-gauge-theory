import PaperStep12SphereInvariance

/-! Actual S³ angular integrals: normalize the true Haar-induced
measure and use native finite-coordinate permutation isometries.
No arbitrary formal average is substituted. -/
noncomputable section
open MeasureTheory Set Metric Finset
open scoped BigOperators
namespace Paper.Step12SphereSecondMoments
open Paper.Step12SphereMeasure Paper.Step12SphereInvariance

instance : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)

def sphereHomeomorph (f:E≃ₗᵢ[ℝ] E):S≃ₜS where
  toFun:=sphereMap f
  invFun:=sphereMap f.symm
  left_inv u:=by apply Subtype.ext; exact f.symm_apply_apply u.val
  right_inv u:=by apply Subtype.ext; exact f.apply_symm_apply u.val
  continuous_toFun:=sphereMap_continuous f
  continuous_invFun:=sphereMap_continuous f.symm

def avg (g:S→ℝ):ℝ:= (∫ u,g u ∂(volume:Measure E).toSphere)/(2*Real.pi^2)

theorem avg_rotation (f:E≃ₗᵢ[ℝ] E) (g:S→ℝ) :
    avg (fun u=>g (sphereMap f u))=avg g:=by
  unfold avg
  rw [(actual_sphere_rotation f).integral_comp
    (sphereHomeomorph f).measurableEmbedding g]

def coord (i:Fin 4) (u:S):ℝ:=u.val i

theorem coord_cont (i:Fin 4):Continuous (coord i):=by
  have h:Continuous (fun f:E=>f i):=PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) i
  exact h.comp continuous_subtype_val

theorem avg_one : avg (fun _=>1)=1 := by
  unfold avg
  rw [integral_const]
  simp only [smul_eq_mul,mul_one,actual_area]
  exact div_self (by positivity : 2*Real.pi^2≠0)

theorem avg_sum (g:Fin 4→S→ℝ) (hg:∀ i,Continuous (g i)) :
    avg (fun u=>∑ i,g i u)=∑ i,avg (g i) := by
  unfold avg
  rw [integral_finsetSum]
  · rw [sum_div]
  · intro i _
    exact (hg i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def permute (e:Fin 4≃Fin 4):E≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

theorem coord_permute (e:Fin 4≃Fin 4) (i:Fin 4) (u:S) :
    coord i (sphereMap (permute e) u)=coord (e.symm i) u :=rfl

theorem moment_permute (e:Fin 4≃Fin 4) (i:Fin 4) (n:ℕ) :
    avg (fun u=>coord (e.symm i) u^n)=avg (fun u=>coord i u^n) := by
  have h:=avg_rotation (permute e) (fun u=>coord i u^n)
  simpa only [coord_permute] using h

theorem actual_second_moment (i:Fin 4):avg (fun u=>coord i u^2)=1/4:=by
  have he:∀ j:Fin 4,avg (fun u=>coord j u^2)=avg (fun u=>coord i u^2):=by
    intro j
    have h:=moment_permute (Equiv.swap i j) i 2
    simpa using h
  have hs:∀ u:S,∑ j:Fin 4,coord j u^2=1:=by
    intro u
    simp only [coord,←EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp u.property,one_pow]
  have h:=avg_sum (fun i u=>coord i u^2) (fun i=>(coord_cont i).pow 2)
  rw [show (fun u:S=>∑ j:Fin 4,coord j u^2)=(fun _=>1) by funext u; exact hs u,avg_one] at h
  rw [show (∑ j:Fin 4,avg (fun u=>coord j u^2))=
      ∑ _j:Fin 4,avg (fun u=>coord i u^2) by apply sum_congr rfl; intro j _;exact he j] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

end Paper.Step12SphereSecondMoments
#print axioms Paper.Step12SphereSecondMoments.avg_rotation
#print axioms Paper.Step12SphereSecondMoments.avg_one
#print axioms Paper.Step12SphereSecondMoments.avg_sum
#print axioms Paper.Step12SphereSecondMoments.moment_permute
#print axioms Paper.Step12SphereSecondMoments.actual_second_moment
