import ActualOldNativeRootLogPhysicalFiberPrice432
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.BigOperators
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory
open scoped BigOperators Matrix ENNReal
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualOldNativeRootLogCompletePhysicalPrice432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:NativeSite m)
    (raw flat:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (lo hi:ℝ)(hlo:0<lo)(hhi:0≤hi)(B:ℝ)(hB:0≤B)
    (hr:∀i p,IntervalIntegrable (actualOldNativeRootContourIntegrand432 raw lo hi i p) volume 0 1)
    (hf:∀i p,IntervalIntegrable (actualOldNativeRootContourIntegrand432 flat lo hi i (matchPath i p)) volume 0 1)
    (h:∀i t,t∈Set.Icc (0:ℝ) 1→∀a:Fin 3,
      (∑'p:(raw.bank 0).Path i i,ENNReal.ofReal ((raw.bank 0).weight i i p*
        ‖(raw.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((raw.shape _).shape i i p) a a-
          (flat.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((flat.shape _).shape i i (matchPath i p)) a a‖))≤ENNReal.ofReal B):
    (∑i∈((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeCompressionRootParent432 L i=x)),
      ∑'p:(raw.bank 0).Path i i,ENNReal.ofReal ((raw.bank 0).weight i i p*
        ‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖))≤
      ENNReal.ofReal (((4*L^4+4:ℕ):ℝ)*((actualOldNativeContourLogBound432 lo hi*hi/4)*(3*B))):=by
  classical
  let S:=((Finset.univ:Finset (ActualOldNativeSpinCompression432 n m)).filter
      (fun i=>actualOldNativeCompressionRootParent432 L i=x))
  let C:=actualOldNativeContourLogBound432 lo hi*hi/4*(3*B)
  have hC:0≤C:=by dsimp [C,actualOldNativeContourLogBound432];positivity
  have hFinite(i:ActualOldNativeSpinCompression432 n m)(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1)(a:Fin 3)
    (keep:Finset ((raw.bank 0).Path i i)):
      (∑p∈keep,(raw.bank 0).weight i i p*
        ‖(raw.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((raw.shape _).shape i i p) a a-
          (flat.bank (actualOldNativeCompressionContourPoint432 lo hi t)).coeff i i
          ((flat.shape _).shape i i (matchPath i p)) a a‖)≤B:=by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _=>mul_nonneg ((raw.bank 0).weight_nonneg i i p) (norm_nonneg _))]
    exact (ENNReal.sum_le_tsum _).trans (h i t ht a)
  have hRoot(i:ActualOldNativeSpinCompression432 n m):
    (∑'p:(raw.bank 0).Path i i,ENNReal.ofReal ((raw.bank 0).weight i i p*
        ‖actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi i p‖))≤ENNReal.ofReal C:=by
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro keep
    rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>mul_nonneg ((raw.bank 0).weight_nonneg i i p) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (actualOldNativeRootLogFiniteCompleteColorPrice432 raw flat matchPath lo hi hlo hhi
      i keep B hB (fun p _=>hr i p) (fun p _=>hf i p) (fun t ht a=>hFinite i t ht a keep))
  calc
    _≤∑i∈S,ENNReal.ofReal C:=Finset.sum_le_sum (fun i _=>hRoot i)
    _=ENNReal.ofReal ((S.card:ℝ)*C):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hC)]
      simp
    _≤_:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldNativeCompressionRootParentCard432 L hL hn x) hC)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootLogCompletePhysicalPrice432
