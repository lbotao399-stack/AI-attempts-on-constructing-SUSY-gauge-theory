import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! Literal primary (10.25),(10.27) ratio envelope. Each actual ordered
linear/quadratic term has its own one or two endpoint blocks, counting
both occurrences even if they coincide. A real scalar coordinate
roster lists every color endpoint; no distinct-vertex substitution. -/
namespace XuGap.ActualRatioEndpointEnvelope851
open scoped BigOperators
noncomputable section
variable {I G:Type}[Fintype I][DecidableEq I][Fintype G]

def endpointMult (l:List I)(i:I):ℝ:=(l.count i:ℝ)

omit [Fintype I] in
theorem endpointMult_nonneg (l:List I)(i:I):0≤endpointMult l i:=Nat.cast_nonneg _

theorem actualEndpointQuadratic (l:List I)(z:I→ℝ):
    ∑ i:I,endpointMult l i*(z i)^2=(l.map (fun i=>(z i)^2)).sum:=by
  induction l with
  | nil => simp [endpointMult]
  | cons a l ih =>
    have he : ∀ i:I,endpointMult (a::l) i=endpointMult l i+(if a=i then 1 else 0):=by
      intro i
      by_cases h:a=i <;> simp [endpointMult,h]
    simp_rw [he,add_mul,Finset.sum_add_distrib]
    rw [ih]
    have hs:(∑ i:I,(if a=i then (1:ℝ) else 0)*(z i)^2)=(z a)^2:=by
      simp [ite_mul]
    rw [hs]
    simp [add_comm]

theorem actualEndpointMass (l:List I):∑ i:I,endpointMult l i=(l.length:ℝ):=by
  simpa using actualEndpointQuadratic l (fun _=> (1:ℝ))

/-- True exponent coefficient b=x², not x, as in (10.25). -/
theorem actualRatioOne (x P:ℝ)(φ:ℂ)(hx:0≤x)(hx1:x≤1)(hP:0≤P)
    (hφ:‖φ‖≤x^2*P):
    ‖Complex.exp φ-1‖≤x*Real.exp (2*x*P):=by
  have he : ‖Complex.exp φ-1‖≤‖φ‖*Real.exp ‖φ‖:=by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp φ 1
  let y:=x*P
  have hy:0≤y:=mul_nonneg hx hP
  have hxy:x^2*P≤y:=by dsimp [y]; nlinarith only [mul_le_mul_of_nonneg_right hx1 (mul_nonneg hx hP)]
  have hp:‖φ‖≤y:=hφ.trans hxy
  calc
    _≤‖φ‖*Real.exp ‖φ‖:=he
    _≤(x^2*P)*Real.exp y:=mul_le_mul hφ (Real.exp_le_exp.mpr hp) (Real.exp_nonneg _) (by positivity)
    _=x*(y*Real.exp y):=by dsimp [y]; ring
    _≤x*(Real.exp y*Real.exp y):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show y≤Real.exp y by linarith [Real.add_one_le_exp y]) (Real.exp_nonneg _)) hx
    _=_:=by rw [←Real.exp_add]; dsimp [y]; ring_nf

def actualRatioEnvelope (l:List I)(x:ℝ)(z:I→ℝ):ℝ:=
  x*Real.exp (2*x*(1+∑ i:I,endpointMult l i*(z i)^2))

theorem actualPhysicalRatioPointwise (l:List I)(x:ℝ)(φ:(I→ℝ)→ℂ)
    (hx:0≤x)(hx1:x≤1)
    (hφ:∀ z,‖φ z‖≤x^2*(1+(l.map (fun i=>(z i)^2)).sum)):
    ∀ z,‖Complex.exp (φ z)-1‖≤actualRatioEnvelope l x z:=by
  intro z
  unfold actualRatioEnvelope
  rw [actualEndpointQuadratic]
  have hP : 0 ≤ 1+(l.map (fun i=>(z i)^2)).sum := by
    have hs : 0 ≤ (l.map (fun i=>(z i)^2)).sum := List.sum_nonneg (by intro u hu; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu; positivity)
    linarith
  exact actualRatioOne x _ _ hx hx1 hP (hφ z)

omit [Fintype I] in
/-- Every actual repeated scalar endpoint is included in the same
support hit. Thus no independent smallness of the diagonal tilt is
assumed after coordinate multiplicities have been forgotten. -/
theorem actualEndpointColumnSmall (ends:G→List I)(x:G→ℝ)(D:ℕ)(H:ℝ)
    (hx:∀ g,0≤x g)(hD:∀ g,(ends g).length≤D)
    (hHit:∀ i,(∑ g:G,if i∈ends g then x g else 0)≤H):
    ∀ i,16*(∑ g:G,endpointMult (ends g) i*x g)≤16*(D:ℝ)*H:=by
  intro i
  have hq:(∑ g:G,endpointMult (ends g) i*x g)≤(D:ℝ)*(∑ g:G,if i∈ends g then x g else 0):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g _
    by_cases h:i∈ends g
    · rw [if_pos h]
      apply mul_le_mul_of_nonneg_right _ (hx g)
      unfold endpointMult
      exact_mod_cast (List.count_le_length.trans (hD g))
    · rw [if_neg h,mul_zero]
      have hc:(ends g).count i=0:=List.count_eq_zero.mpr h
      simp [endpointMult,hc]
  have hh:=mul_le_mul_of_nonneg_left (hHit i) (Nat.cast_nonneg D)
  linarith

end
end XuGap.ActualRatioEndpointEnvelope851
#print axioms XuGap.ActualRatioEndpointEnvelope851.actualEndpointQuadratic
#print axioms XuGap.ActualRatioEndpointEnvelope851.actualEndpointMass
#print axioms XuGap.ActualRatioEndpointEnvelope851.actualRatioOne
#print axioms XuGap.ActualRatioEndpointEnvelope851.actualPhysicalRatioPointwise
#print axioms XuGap.ActualRatioEndpointEnvelope851.actualEndpointColumnSmall
