import Cutoff.Transition
/-! Direct thermal source-equation candidate. Uses #3125 exact original
right SD receiver and native pair pull. Native compile pending. -/
set_option autoImplicit false
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
variable {n:Type*}[LinearOrder n][Fintype n]
variable {Q C A P:Op n}(g:Cᵀ= -C)
lemma thermal_split
    (hp:P*(1+A)=A)(L:FC n→ₗ[ℂ] ℂ)
    (ha:(fun i=>L (takeF i))=A*ᵥ(fun i=>L (coupleRow C i))):
    P*ᵥ(fun i=>L (exteriorAction g (gen i)))=(fun i=>L (takeF i)) ∧
      (1-P)*ᵥ(fun i=>L (exteriorAction g (gen i)))=(fun i=>L (coupleRow C i)):=by
  let v:=fun i=>L (coupleRow C i)
  have he:(fun i=>L (exteriorAction g (gen i)))=(1+A)*ᵥv:=by
    simp only [add_mulVec,one_mulVec]
    rw [←ha]
    funext i
    rw [exterior_gen,map_add,Pi.add_apply,add_comm]
    rfl
  rw [he,←mulVec_mulVec,hp,←ha,←mulVec_mulVec]
  have H:(1-P)*(1+A)=1:=by rw [sub_mul,one_mul,hp,add_sub_cancel_right]
  rw [H,one_mulVec]
  exact ⟨rfl,rfl⟩
lemma thermal_relation {v:Wave n}(X:FC n)(hA:(A*C)ᵀ= -(A*C))
    :
    let L:FC n→ₗ[ℂ] ℂ:=(matrixElement v (pairWave (A*C))).comp (LinearMap.mulLeft ℂ X)
    (fun i=>L (takeF i))=A*ᵥ(fun i=>L (coupleRow C i)):=by
  intro L
  funext i
  change inner ℂ v (acts (X*takeF i) (pairWave (A*C)))=_
  rw [act_mul,pull hA i]
  have he:coupleRow (A*C) i=∑ j,A i j•coupleRow C j:=by
    unfold coupleRow
    simp_rw [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [sum_comm]
  rw [he,act_sum]
  simp_rw [act_smul,map_sum,map_smul,inner_sum,inner_smul_right]
  simp [L,mulVec,dotProduct,act_mul]

variable (q:IsStarProjection Q)(d:Q*C=C*Qᵀ)(u:C∈unitary (Op n))
/-- The existing source_equation argument with only its right split changed;
P is not assumed to be a projector. -/
include q d
theorem thermal_source_equation (hp:P*(1+A)=A)
    (hA:(A*C)ᵀ= -(A*C))(v:Wave n)(hv:Sea Q v)(x:Grass n):
    overlapPair Q P*ᵥ(fun j=>transition g v (pairWave (A*C)) (x*gen j))=
      ((1-Q)-Q)*ᵥ(C*ᵥ(fun j=>transition g v (pairWave (A*C)) (deriv j x))) :=by
  let L:=matrixElement v (pairWave (A*C))
  have a:∀ B,L (lineOp Q*B)=L B:=by
    intro B
    change inner ℂ v (acts (lineOp Q*B) (pairWave (A*C)))=_
    rw [act_mul,←act_inner,(line_proj q).isSelfAdjoint,hv.1]
  let Lx:=L.comp (LinearMap.mulLeft ℂ (exteriorAction g x))
  have hrel:(fun i=>Lx (takeF i))=A*ᵥ(fun i=>Lx (coupleRow C i)):=
    thermal_relation (C:=C) (A:=A) (v:=v) (exteriorAction g x) hA
  have k:=thermal_split g hp Lx hrel
  let y:=exteriorAction g (subst (-1:Op n) x)
  let φ:=L.comp (LinearMap.mulRight ℂ y)
  have t:∀ B,φ (lineOp Q*B)=φ B:=by
    intro B
    simp only [φ,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,a]
  have h₀:=band_left_zero q φ t
  have h₁:=band_left q d φ t
  simp only [φ,y,LinearMap.comp_apply,LinearMap.mulRight_apply] at h₀ h₁
  simp only [Lx,LinearMap.comp_apply,LinearMap.mulLeft_apply,←map_mul] at k
  change overlapPair Q P *ᵥ (fun j=>L (exteriorAction g (x*gen j)))=
    ((1-Q)-Q)*ᵥ(C*ᵥ(fun j=>L (exteriorAction g (deriv j x))))
  rw [overlapPair,add_mulVec,←mulVec_mulVec,←mulVec_mulVec,k.1,k.2,
    pass_take,pass_put,mulVec_add,mulVec_add,h₀,sub_mulVec (1:Op n) Q
      (fun i=>L (coupleRow C i* _)),one_mulVec,h₁,sub_self,add_zero,add_zero,
    neg_mulVec,mulVec_neg]
  simp only [sub_mulVec,one_mulVec]
  abel

include u
theorem thermal_transition_deriv (hp:P*(1+A)=A)(hA:(A*C)ᵀ= -(A*C))
    (v:Wave n)(hv:Sea Q v)(i:n)(x:Grass n):
    transition g v (pairWave (A*C)) (deriv i x)=
      ∑ j,(star C*((1-Q)-Q)*overlapPair Q P) i j*
        transition g v (pairWave (A*C)) (x*gen j):=by
  change _=((star C*((1-Q)-Q)*overlapPair Q P)*ᵥ
    (fun j=>transition g v (pairWave (A*C)) (x*gen j))) i
  rw [←mulVec_mulVec,thermal_source_equation g q d hp hA v hv,
    ←mulVec_mulVec,mulVec_mulVec _ ((1-Q)-Q) ((1-Q)-Q),
    chirality_twice q,one_mulVec,mulVec_mulVec,u.1,one_mulVec]
  rfl
end Paper.CutComparison
