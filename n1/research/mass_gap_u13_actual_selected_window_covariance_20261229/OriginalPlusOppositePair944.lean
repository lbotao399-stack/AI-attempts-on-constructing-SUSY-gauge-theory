import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact finite half-overlap two-projection algebra. Nonzero
subunit plus eigenvalue is also an opposite-complement eigenvalue.
Only same two idempotents and complementary chiral projection are used. -/
namespace XuGap
open Module
variable {V:Type*} [AddCommGroup V] [Module ℂ V]

theorem originalPlusOppositePair944 (P F:Module.End ℂ V)
    (hP:∀ u,P (P u)=P u) (hF:∀ u,F (F u)=F u)
    (u:V) (hu:u≠0) (l:ℂ) (h0:l≠0) (h1:l≠1)
    (he:P (F u)=l • u):
    let v:=F u-P (F u)
    v≠0 ∧ P v=0 ∧ (v-F v)-P (v-F v)=l • v := by
  intro v
  have hv:v=F u-l • u:=by rw [←he]
  have hPv:P v=0:=by dsimp [v]; rw [map_sub,hP,sub_self]
  have hFv:F v=F u-l • F u:=by rw [hv,map_sub,map_smul,hF]
  have hPFv:P (F v)=l • u-l • (l • u):=by rw [hFv,map_sub,map_smul,he]
  have hnon:v≠0:=by
    intro hz
    have huv:F u=l • u:=sub_eq_zero.mp (hv ▸ hz)
    have h:=hF u
    rw [huv,map_smul,huv] at h
    have hmul:(l*l-l) • u=0:=by rw [sub_smul,mul_smul,h,sub_self]
    have hz':l*l-l=0:=(smul_eq_zero.mp hmul).resolve_right hu
    have heq:l*(l-1)=0:=by rw [mul_sub,mul_one,hz']
    exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left h0))
  refine ⟨hnon,hPv,?_⟩
  rw [show P (v-F v)=P v-P (F v) from map_sub P v (F v),hPv,zero_sub,hPFv,hFv,hv]
  simp only [smul_sub]
  abel

#print axioms originalPlusOppositePair944
end XuGap
