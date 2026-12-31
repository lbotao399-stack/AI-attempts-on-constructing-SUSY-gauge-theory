import ActualOldGroupedRotorLocalPriceFromBounds432
import XuGap.ActualU1AdmittedPolarityU01
import XuGap.ActualU1GaugeContinuityU01

/-! Exact original old admitted rotor neighborhood without
a substitute spectral margin. Original nonzero physical
collar density is open by its actual native continuity.
The original slack theorem applies throughout that same
rotor neighborhood; actual 12-column HS block bound is
12 times whole operator norm squared, NOT 144. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1GaugeContinuityU01
open scoped BigOperators Matrix Matrix.L2OpNorm
open Filter
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Sum only the twelve output-site coordinates of one
actual unit input column. This is bounded by its complete
native spin/color/site Hilbert norm, with no volume factor. -/
theorem actualOldNativeSiteBlockColumnHS432(A:Op n)(x y:Site n)(j:OldFermionFiber):
    (∑i:OldFermionFiber,‖A (x,i) (y,j)‖^2)≤‖A‖^2:=by
  classical
  let v:=EuclideanSpace.basisFun (Slot n) ℂ (y,j)
  have hv:‖v‖=1:=(EuclideanSpace.basisFun (Slot n) ℂ).orthonormal.norm_eq_one (y,j)
  let w:EuclideanSpace ℂ (Slot n):=
    (EuclideanSpace.equiv (Slot n) ℂ).symm (A *ᵥ (WithLp.equiv 2 _ v))
  have hw:‖w‖≤‖A‖:=by
    simpa [w,hv] using Matrix.l2_opNorm_mulVec A v
  have he:∀i:Slot n,w i=A i (y,j):=by
    intro i
    simp [w,v,Matrix.mulVec,EuclideanSpace.basisFun_apply]
  calc
    _≤∑z:Slot n,‖A z (y,j)‖^2:=by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (fun s _=>Finset.sum_nonneg fun t _=>sq_nonneg _)
        (Finset.mem_univ x)
    _=‖w‖^2:=by rw [EuclideanSpace.norm_sq_eq];simp_rw [he]
    _≤_:=pow_le_pow_left₀ (norm_nonneg _) hw 2

/-- Sharp column count twelve makes literal original cutoff
lower plateau exactly sufficient. No individual entrywise
count squared or dimension-dependent whole matrix bound. -/
theorem actualOldNativeSiteBlockHS_cap432(A:Op n)(x y:Site n):
    actualOldBlockHSsq (actualOldSiteBlock A x y)≤12*‖A‖^2:=by
  unfold actualOldBlockHSsq actualOldSiteBlock
  rw [Finset.sum_comm]
  calc
    _≤∑j:OldFermionFiber,‖A‖^2:=
      Finset.sum_le_sum fun j _=>actualOldNativeSiteBlockColumnHS432 A x y j
    _=_:=by simp [OldFermionFiber] <;> ring

theorem actualOldAdmittedSlackBlockCap432(k:ℕ)(U:Config n)(β:ℝ)
    (hU:gaugeDensity β U≠0)(x y:Site n):
    actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) x y)≤
      12*(1023/1024:ℝ)^(2*k):=by
  have hT:=actual_slack_admitted β U hU
  have hPow:‖(slack (wilsonH U))^k‖≤(1023/1024:ℝ)^k:=
    (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hT k)
  refine (actualOldNativeSiteBlockHS_cap432 _ _ _).trans ?_
  rw [Nat.mul_comm 2 k,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPow 2) (by norm_num)

/-- Original true nonzero gauge density is open on the same
actual physical rotor (its exact continuous trig movement is
the remaining elementary native receipt hMove). No need to
tighten q or replace the original physical weak support. -/
theorem actualOldAdmittedRotorNeighborhood432(k:ℕ)
    (β:ℝ)(U:Config n)(e:Link n)(a:Fin 3)(hU:gaugeDensity β U≠0)
    (hMove:ContinuousAt (fun τ:ℝ=>(colorRotation e a).flow.move τ U) 0)
    (hZero:(colorRotation e a).flow.move 0 U=U):
    ∀ᶠ τ in 𝓝 (0:ℝ),
      ‖slack (wilsonH ((colorRotation e a).flow.move τ U))‖≤1023/1024∧
      ∀x y:Site n,actualOldBlockHSsq
        (actualOldSiteBlock ((slack (wilsonH ((colorRotation e a).flow.move τ U)))^k) x y)
          ≤12*(1023/1024:ℝ)^(2*k):=by
  have hc:ContinuousAt (fun τ:ℝ=>gaugeDensity β ((colorRotation e a).flow.move τ U)) 0:=
    (gaugeDensity_continuous β).continuousAt.comp hMove
  have hn:∀ᶠ τ in 𝓝 (0:ℝ),gaugeDensity β ((colorRotation e a).flow.move τ U)≠0:=by
    apply hc.eventually_ne
    simpa [hZero] using hU
  filter_upwards [hn] with τ hτ
  exact ⟨actual_slack_admitted β _ hτ,fun x y=>actualOldAdmittedSlackBlockCap432 k _ β hτ x y⟩

end
end XuGap.ActualMicroscopicRowsU01
