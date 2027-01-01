import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Ordered two-tensor bridge contraction, used for the original
quartic exchange of two cubic forces. Source and bridge majorants
are all nonnegative weights on the genuine numbered rosters.
No independence, disjoint-support, or fitted inverse is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R S I J U V:Type}[Fintype R][Fintype S][Fintype I][Fintype J][Fintype U][Fintype V]

def rawTopNativeTensorBridge432(T:R→I→U→ℝ)(G:I→J→ℝ)(H:S→J→V→ℝ)(r:R)(u:U)(v:V):ℝ:=
  ∑i:I,∑j:J,∑s:S,T r i u*G i j*H s j v

theorem rawTopNativeTensorBridgeMajorant432
    (T:R→I→U→ℝ)(G:I→J→ℝ)(H:S→J→V→ℝ)
    (A:R→I→U→ℝ)(B:I→J→ℝ)(C:S→J→V→ℝ)
    (w:R→U→V→ℝ)(hw0:∀r u v,0≤w r u v)
    (hA0:∀r i u,0≤A r i u)(hB0:∀i j,0≤B i j)(hC0:∀s j v,0≤C s j v)
    (hTerm:∀r i u j s v,w r u v*(|T r i u| *|G i j| *|H s j v|)≤A r i u*B i j*C s j v)
    (r:R)(u:U)(v:V):
    w r u v*|rawTopNativeTensorBridge432 T G H r u v|≤
      ∑i:I,∑j:J,∑s:S,A r i u*B i j*C s j v:=by
  unfold rawTopNativeTensorBridge432
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (hw0 _ _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (hw0 _ _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (hw0 _ _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [abs_mul,abs_mul]
  exact hTerm r i u j s v

theorem rawTopNativeTensorBridgeRootCap432
    (T:R→I→U→ℝ)(G:I→J→ℝ)(H:S→J→V→ℝ)
    (A:R→I→U→ℝ)(B:I→J→ℝ)(C:S→J→V→ℝ)
    (w:R→U→V→ℝ)(hw0:∀r u v,0≤w r u v)
    (hA0:∀r i u,0≤A r i u)(hB0:∀i j,0≤B i j)(hC0:∀s j v,0≤C s j v)
    (hTerm:∀r i u j s v,w r u v*(|T r i u| *|G i j| *|H s j v|)≤A r i u*B i j*C s j v)
    (KA KB KC:ℝ)(hKB:0≤KB)(hKC:0≤KC)
    (hA:∀r,∑i:I,∑u:U,A r i u≤KA)
    (hB:∀i,∑j:J,B i j≤KB)
    (hC:∀j,∑s:S,∑v:V,C s j v≤KC)(r:R):
    ∑u:U,∑v:V,w r u v*|rawTopNativeTensorBridge432 T G H r u v|≤KA*KB*KC:=by
  refine (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun v _=>
    rawTopNativeTensorBridgeMajorant432 T G H A B C w hw0 hA0 hB0 hC0 hTerm r u v))).trans ?_
  have hReorder:(∑u:U,∑v:V,∑i:I,∑j:J,∑s:S,A r i u*B i j*C s j v)=
      ∑i:I,∑u:U,A r i u*(∑j:J,B i j*(∑s:S,∑v:V,C s j v)):=by
    calc
      _=∑i:I,∑u:U,∑j:J,∑s:S,∑v:V,A r i u*B i j*C s j v:=by
        let E:U×(V×(I×(J×S)))≃I×(U×(J×(S×V))):={
          toFun x:=(x.2.2.1,x.1,x.2.2.2.1,x.2.2.2.2,x.2.1)
          invFun x:=(x.2.1,x.2.2.2.2,x.1,x.2.2.1,x.2.2.2.1)
          left_inv x:=by rcases x with ⟨u,v,i,j,s⟩;rfl
          right_inv x:=by rcases x with ⟨i,u,j,s,v⟩;rfl}
        have hh:=Fintype.sum_equiv E
          (fun x:U×(V×(I×(J×S)))=>A r x.2.2.1 x.1*B x.2.2.1 x.2.2.2.1*C x.2.2.2.2 x.2.2.2.1 x.2.1)
          (fun x:I×(U×(J×(S×V)))=>A r x.1 x.2.1*B x.1 x.2.2.1*C x.2.2.2.1 x.2.2.1 x.2.2.2.2)
          (fun _=>rfl)
        simpa only [Fintype.sum_prod_type] using hh
      _=_:=by
        simp_rw [←Finset.mul_sum,mul_assoc]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro u _
        exact (Finset.mul_sum ..).symm
  rw [hReorder]
  have hBC(i:I):∑j:J,B i j*(∑s:S,∑v:V,C s j v)≤KB*KC:=by
    refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hC j) (hB0 i j))).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hB i) hKC
  refine (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (hBC i) (hA0 r i u)))).trans ?_
  simp_rw [←Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hA r) (mul_nonneg hKB hKC)).trans_eq (by ring)
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorBridgeRootCap432
