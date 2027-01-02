import LiteralThermalWardSource
/-! Undivided thermal source normalization by actual fixed top receiver.
Candidate against #3125; native replay pending. -/
set_option autoImplicit false
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace
variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable {Q C A P : Op n}(q:IsStarProjection Q)(d:Q*C=C*Qᵀ)
  (u:C∈unitary (Op n))(g:Cᵀ= -C)
include q d u in
lemma thermal_top_factor (v w:Wave n):
    transition g v w Paper.top=
      transition g v (filled Q C) Paper.top*inner ℂ (pairWave C) w:=by
  obtain ⟨c,a⟩:=top_state u g v
  change inner ℂ v (acts (exteriorAction g Paper.top) w)=_
  change _=inner ℂ v (acts (exteriorAction g Paper.top) (filled Q C))*_
  rw [←act_inner,←act_inner,a,inner_smul_left,inner_smul_left,
    paired_inner q (paired_sea q d u g),mul_one]

variable (R:Matrix l n ℂ)(W:Matrix n l ℂ)(a:R*W=1)(b:W*R=1)
include q d u b in
lemma thermal_top_on_source (v w:Wave n):
    transition g v w (subst R Paper.top)=
      transition g v (filled Q C) (subst R Paper.top)*inner ℂ (pairWave C) w:=by
  rw [subst_top R W b,map_smul,map_smul,thermal_top_factor q d u g,
    smul_eq_mul,smul_eq_mul,mul_assoc]

variable {K:Matrix l l ℂ}(s:Wᵀ*(star C*((1-Q)-Q))*W=K)(k:Kᵀ= -K)
include q d u a b s k in
theorem thermal_all_sources (hp:P*(1+A)=A)(hA:(A*C)ᵀ= -(A*C))
    {D:Matrix l l ℂ}(o:overlapPair Q P*W=W*D)(z:(K*D)ᵀ= -(K*D))
    (x:Grass l):
    berezinOn (gaussianOn (K*D)*x)*inner ℂ (pairWave C) (pairWave (A*C))=
      transition g (filled Q C) (pairWave (A*C)) (subst R x)*berezinOn (gaussianOn K):=by
  have v:=paired_sea q d u g
  have m:Wᵀ*(star C*((1-Q)-Q)*overlapPair Q P)*W=K*D:=by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,o,←Matrix.mul_assoc,←Matrix.mul_assoc,s]
  rw [change_gaussian R W a b _ (thermal_transition_deriv g q d u hp hA _ v) m z,
    thermal_top_on_source q d u g R W b]
  have h:=top_reference q d u g R W a b s k
  -- The original fixed reference top coefficient times its Berezin
  -- orientation equals one, with no division by the thermal scalar.
  calc
    _ = berezinOn (gaussianOn (K*D)*x)*
      (inner ℂ (pairWave C) (pairWave (A*C))*
        (berezinOn (gaussianOn K)*
          transition g (filled Q C) (filled Q C) (subst R Paper.top))) := by
        rw [h,mul_one]
    _ = _:=by ring
end Paper.CutComparison
