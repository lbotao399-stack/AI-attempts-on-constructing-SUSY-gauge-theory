import PaperStep12SphereSecondMoments
import PaperStep12SpherePlane
import PaperStep12ActualAnnularTrace

/-! Actual Haar S³ fourth moments from the true native rotations.
The two angular equations are now consequences of integration
rather than supplied numerical moments. -/
noncomputable section
open MeasureTheory Set Metric Finset
open scoped BigOperators
namespace Paper.Step12SphereFourthMoments
open Paper.Step12SphereMeasure Paper.Step12SphereInvariance
open Paper.Step12SphereSecondMoments Paper.Step12SpherePlane

def avgLinear : C(S,ℝ)→ₗ[ℝ]ℝ where
  toFun g:=avg g
  map_add' f g:=by
    unfold avg
    change (∫ u,f u+g u ∂(volume:Measure E).toSphere)/(2*Real.pi^2)=_
    rw [integral_add (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),add_div]
  map_smul' r f:=by
    unfold avg
    change (∫ u,r • f u ∂(volume:Measure E).toSphere)/(2*Real.pi^2)=_
    rw [integral_smul]
    simp only [smul_eq_mul,RingHom.id_apply]
    ring

def w (i:Fin 4):C(S,ℝ):=⟨coord i,coord_cont i⟩
@[simp] theorem w_apply (i:Fin 4) (u:S):w i u=coord i u:=rfl

def a4:ℝ:=avgLinear (w 0^4)
def a22:ℝ:=avgLinear (w 0^2*w 1^2)

theorem marginal_fourth (i:Fin 4):avgLinear (w i^4)=a4:=by
  have h:=moment_permute (Equiv.swap 0 i) 0 4
  change avg (fun u=>coord i u^4)=avg (fun u=>coord 0 u^4)
  simpa using h

theorem pair_perm (i j:Fin 4) (h:i≠j):∃ e:Equiv.Perm (Fin 4),e.symm 0=i ∧ e.symm 1=j:=by
  let f:Fin 2→Fin 4:=fun k=>if k=0 then i else j
  let g:Fin 2→Fin 4:=fun k=>if k=0 then 0 else 1
  have hf:Function.Injective f:=by
    intro u v hu
    fin_cases u <;> fin_cases v <;> simp [f,h,Ne.symm h] at hu ⊢
  have hg:Function.Injective g:=by
    intro u v hu
    fin_cases u <;> fin_cases v <;> simp [g] at *
  obtain ⟨e,he⟩:=Equiv.Perm.exists_extending_pair f g hf hg
  have h0:e i=0:=by simpa [f,g] using he 0
  have h1:e j=1:=by simpa [f,g] using he 1
  exact ⟨e,e.symm_apply_eq.mpr h0.symm,e.symm_apply_eq.mpr h1.symm⟩

theorem mixed_fourth (i j:Fin 4) (h:i≠j):avgLinear (w i^2*w j^2)=a22:=by
  obtain ⟨e,h0,h1⟩:=pair_perm i j h
  have h:=avg_rotation (permute e) (fun u=>coord 0 u^2*coord 1 u^2)
  change avg (fun u=>coord i u^2*coord j u^2)=avg (fun u=>coord 0 u^2*coord 1 u^2)
  simpa only [coord_permute,h0,h1] using h

theorem actual_odd_moments :
    avgLinear (w 0^3*w 1)=0 ∧ avgLinear (w 0*w 1^3)=0:=by
  have h0:∀ u:S,coord 0 (sphereMap flipIsometry u)=-(coord 0 u):=fun u=>flip_map0 u.val
  have h1:∀ u:S,coord 1 (sphereMap flipIsometry u)=coord 1 u:=fun u=>flip_map1 u.val
  have h:=avg_rotation flipIsometry (fun u=>coord 0 u^3*coord 1 u)
  have h':avg (fun u=>-(coord 0 u^3*coord 1 u))=avg (fun u=>coord 0 u^3*coord 1 u):=by
    have e:(fun u:S=>coord 0 (sphereMap flipIsometry u)^3*coord 1 (sphereMap flipIsometry u))=
        (fun u=>-(coord 0 u^3*coord 1 u)):=by funext u; rw [h0,h1]; ring
    rwa [e] at h
  have he:avgLinear (-(w 0^3*w 1))=avgLinear (w 0^3*w 1):=h'
  rw [map_neg] at he
  have hh:=avg_rotation flipIsometry (fun u=>coord 0 u*coord 1 u^3)
  have hh':avg (fun u=>-(coord 0 u*coord 1 u^3))=avg (fun u=>coord 0 u*coord 1 u^3):=by
    have e:(fun u:S=>coord 0 (sphereMap flipIsometry u)*coord 1 (sphereMap flipIsometry u)^3)=
        (fun u=>-(coord 0 u*coord 1 u^3)):=by funext u; rw [h0,h1]; ring
    rwa [e] at hh
  have he':avgLinear (-(w 0*w 1^3))=avgLinear (w 0*w 1^3):=hh'
  rw [map_neg] at he'
  constructor <;> linarith

theorem actual_sphere_fourth_sum : 4*a4+12*a22=1:=by
  have hs:∀ u:S,coord 0 u^2+coord 1 u^2+coord 2 u^2+coord 3 u^2=1:=by
    intro u
    have h:=EuclideanSpace.real_norm_sq_eq u.val
    rw [Fin.sum_univ_four,mem_sphere_zero_iff_norm.mp u.property,one_pow] at h
    exact h.symm
  have he:w 0^4+w 1^4+w 2^4+w 3^4+
      (2:ℝ) • (w 0^2*w 1^2)+(2:ℝ) • (w 0^2*w 2^2)+(2:ℝ) • (w 0^2*w 3^2)+
      (2:ℝ) • (w 1^2*w 2^2)+(2:ℝ) • (w 1^2*w 3^2)+(2:ℝ) • (w 2^2*w 3^2) = 1:=by
    ext u
    simp only [ContinuousMap.add_apply,ContinuousMap.pow_apply,ContinuousMap.mul_apply,
      ContinuousMap.one_apply,w_apply,ContinuousMap.smul_apply,smul_eq_mul]
    have h:=congrArg (fun x:ℝ=>x^2) (hs u)
    nlinarith [h]
  have h:=congrArg avgLinear he
  simp only [map_add,map_smul,marginal_fourth,smul_eq_mul] at h
  rw [mixed_fourth 0 1 (by decide),mixed_fourth 0 2 (by decide),
    mixed_fourth 0 3 (by decide),mixed_fourth 1 2 (by decide),
    mixed_fourth 1 3 (by decide),mixed_fourth 2 3 (by decide)] at h
  have ho:avgLinear 1=1:=avg_one
  rw [ho] at h
  linarith

theorem actual_sphere_rotation_fourth : a4=(2*a4+6*a22)/4:=by
  have h0:∀ u:S,coord 0 (sphereMap planeIsometry u)=(coord 0 u+coord 1 u)/Real.sqrt 2:=
    fun u=>plane_map0 u.val
  have h:=avg_rotation planeIsometry (fun u=>coord 0 u^4)
  have hp:∀ u:S,((coord 0 u+coord 1 u)/Real.sqrt 2)^4=
      (coord 0 u^4+4*(coord 0 u^3*coord 1 u)+6*(coord 0 u^2*coord 1 u^2)+
        4*(coord 0 u*coord 1 u^3)+coord 1 u^4)/4:=by
    intro u
    rw [div_pow,show Real.sqrt 2^4=4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num]
    ring
  have hh:avgLinear ((1/4:ℝ) • (w 0^4+(4:ℝ) • (w 0^3*w 1)+(6:ℝ) • (w 0^2*w 1^2)+
      (4:ℝ) • (w 0*w 1^3)+w 1^4))=a4:=by
    change avg (fun u=>(1/4:ℝ)*(coord 0 u^4+4*(coord 0 u^3*coord 1 u)+
      6*(coord 0 u^2*coord 1 u^2)+4*(coord 0 u*coord 1 u^3)+coord 1 u^4))=
      avg (fun u=>coord 0 u^4)
    have e:(fun u:S=>coord 0 (sphereMap planeIsometry u)^4)=
        (fun u=>(1/4:ℝ)*(coord 0 u^4+4*(coord 0 u^3*coord 1 u)+
      6*(coord 0 u^2*coord 1 u^2)+4*(coord 0 u*coord 1 u^3)+coord 1 u^4)):=by
      funext u
      rw [h0,hp]
      ring
    rwa [e] at h
  simp only [map_smul,map_add,smul_eq_mul,
    marginal_fourth,actual_odd_moments.1,actual_odd_moments.2] at hh
  rw [mixed_fourth 0 1 (by decide)] at hh
  linarith

theorem actual_fourth_moments : a4=1/8 ∧ a22=1/24:=by
  exact (Paper.Step12ActualAnnularTrace.sphere_moment_read (1/4) a4 a22
    (by norm_num) actual_sphere_fourth_sum actual_sphere_rotation_fourth).2

end Paper.Step12SphereFourthMoments
#print axioms Paper.Step12SphereFourthMoments.marginal_fourth
#print axioms Paper.Step12SphereFourthMoments.mixed_fourth
#print axioms Paper.Step12SphereFourthMoments.actual_odd_moments
#print axioms Paper.Step12SphereFourthMoments.actual_sphere_fourth_sum
#print axioms Paper.Step12SphereFourthMoments.actual_sphere_rotation_fourth
#print axioms Paper.Step12SphereFourthMoments.actual_fourth_moments
