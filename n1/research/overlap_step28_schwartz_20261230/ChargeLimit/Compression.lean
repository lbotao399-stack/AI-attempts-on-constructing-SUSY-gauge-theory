import ChargeLimit.FixedPairing

/-! Project compact local polynomials to the finite-dimensional space
of translation invariants. Distant graded commutation passes to these
matrices with the same sign. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Vacua
open Physical
variable {T : QuantumTheory} (W : SectorBase T) [FiniteDimensional ℂ (Fixed W)]
    {A B D E : Op T} {p q : Bool} {r s : ℝ}

def compress (A : Op T) : Module.End ℂ (Fixed W) :=
  (project W).toLinearMap.comp (action W A)

lemma compress_left (A : Op T) (x y : Fixed W) :
    ⟪compress W A x,y⟫_ℂ = ⟪action W A x,(y:T.H)⟫_ℂ :=
  (translations W).P_inner _ _

lemma compress_right (A : Op T) (x y : Fixed W) :
    ⟪x,compress W A y⟫_ℂ = ⟪(x:T.H),action W A y⟫_ℂ :=
  (translations W).inner_P _ _

lemma compress_adj (ha : LocalPoly A) (hd : LocalPoly D) (he : Adj A D) (x y : Fixed W) :
    ⟪compress W D x,y⟫_ℂ = ⟪x,compress W A y⟫_ℂ := by
  rw [compress_left,compress_right,action_adj W ha hd he]

lemma action_swap (ha : LocalPoly A) (hd : LocalPoly D) (hD : Adj A D)
    (hb : LocalPoly B) (he : LocalPoly E) (hE : Adj B E)
    (hs : Swap p q A B) (x y : Fixed W) :
    ⟪action W D x,action W B y⟫_ℂ =
      sign (p && q) * ⟪action W E x,action W A y⟫_ℂ := by
  obtain ⟨u,_,_,ht,h₁,h₂⟩ := accessible W y B A hb ha
  refine tendsto_nhds_unique ((action_limit W hb ht h₁ (action W D x)).congr' ?_)
    ((action_limit W ha ht h₂ (action W E x)).const_mul _)
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [image W hd hD.symm x (B (u n)),image W he hE.symm x (A (u n)),
    ← Module.End.mul_apply A B,hs,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
  rfl

lemma compress_swap (ha : LocalAt T 0 r p A) (hb : LocalAt T 0 s q B) :
    compress W A * compress W B = sign (p && q) • (compress W B * compress W A) := by
  let V := kinBase W
  have hA : LocalPoly A := ⟨_,_,ha⟩
  have hB : LocalPoly B := ⟨_,_,hb⟩
  obtain ⟨D,hd,hD⟩ := hA.adjoint V
  obtain ⟨E,he,hE⟩ := hB.adjoint V
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [LinearMap.smul_apply,Module.End.mul_apply,Module.End.mul_apply,inner_smul_right,
    ← compress_adj W hA hd hD,← compress_adj W hB he hE x (compress W A y),compress_left,compress_right W A]
  apply (translations W).two_coefficients (x:=action W B y) (y:=action W E x) (a:=far)
  intro b
  filter_upwards [distant_swap V ha hb b] with t ht
  rw [← action_displace W hB,← action_displace W he]
  exact action_swap W hA hd hD (displace_local V _ hB) (displace_local V _ he)
    (displace_adj V _ hE) ht x y

end ChargeLimit.Vacua
