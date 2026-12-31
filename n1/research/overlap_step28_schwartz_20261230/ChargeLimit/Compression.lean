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
    {A B D : Op T} {p q : Bool} {r s : ℝ}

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
    ← compress_adj W hA hd hD,← compress_adj W hB he hE x (compress W A y)]
  exact Image.compressed W (u:=x) (v:=y) (accessible W y) ha hD hb hE
    (image W hd hD.symm x) (image W he hE.symm x) (image W hA hD y) (image W hB hE y)

end ChargeLimit.Vacua
