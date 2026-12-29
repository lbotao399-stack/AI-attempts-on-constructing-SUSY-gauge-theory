import XuGap.ActualStationaryForceReroot948
import XuGap.ActualStationaryPrimaryInverse948

/-! Root sum for original stationary scalar-force derivative: actual
finite Site n, true shortest lift in ℤ⁴, period-independent price.
The marked force extraction uses this native packing at the same
literal actual root, not a separate selected root distribution. -/
noncomputable section
namespace XuGap.ActualStationaryForceNativeRoot948
open scoped BigOperators
open XuGap.ActualStationaryForceReroot948
open XuGap.ActualStationaryPrimaryInverse948
open XuGap.ActualStationarySliceGeometry948
open XuGap.NativeStationaryInverseRow947
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight XuGap.ActualNativePhysicalSignSize
variable {n:ℕ}[NeZero n]

theorem root_lift_inj (e:Site n):Function.Injective (lift e):=by
  intro x y h
  rw [←lift_shift e x,←lift_shift e y,h]

theorem native_root_sum (e:Site n)(a:ℝ)(ha:0<a):
    (∑ o:Site n,Real.exp (-a*td o e))≤∑' z:Index,inverseEnvelope a z:=by
  let f:=lift e
  have hpt(o:Site n):Real.exp (-a*td o e)=inverseEnvelope a (f o):=by
    unfold f inverseEnvelope
    rw [lift_length,td_sym]
    unfold td
    congr 1
    ring
  simp_rw [hpt]
  rw [←Finset.sum_image (fun x _ y _ h=>root_lift_inj e h)]
  exact (inverseEnvelope_summable a ha).sum_le_tsum _ (fun _ _=>Real.exp_nonneg _)

theorem native_force_rooted (Λ:Type*) (k:ℕ)
    (marks:Site n→Λ→Fin k→Site n) (R:Site n→Λ→ℝ) (z:Site n→Λ→ℝ)
    (e:Site n) (a C:ℝ) (ha:0<a) (hC:0≤C)
    (hz:∀ o l,0≤z o l)
    (hmark:∀ o l,∑ i,td o (marks o l i)≤R o l)
    (hS:∀ o,Summable (fun l=>Real.exp (((k:ℝ)+2)*a*R o l)*z o l))
    (hMass:∀ o,∑' l,Real.exp (((k:ℝ)+2)*a*R o l)*z o l≤C):
    (∑ o,∑' l,∑ i:Fin k,if marks o l i=e then Real.exp (a*(∑ j,td e (marks o l j)))*z o l else 0)
      ≤(k:ℝ)*C*(∑' q:Index,inverseEnvelope a q):=by
  exact force_row_reroot td (fun _ _=>by unfold td;positivity) td_sym td_tri k marks R z e a C _
    ha.le hC (tsum_nonneg (fun _=>Real.exp_nonneg _)) hz hmark hS hMass (native_root_sum e a ha)

end XuGap.ActualStationaryForceNativeRoot948
end
#print axioms XuGap.ActualStationaryForceNativeRoot948.root_lift_inj
#print axioms XuGap.ActualStationaryForceNativeRoot948.native_root_sum
#print axioms XuGap.ActualStationaryForceNativeRoot948.native_force_rooted
