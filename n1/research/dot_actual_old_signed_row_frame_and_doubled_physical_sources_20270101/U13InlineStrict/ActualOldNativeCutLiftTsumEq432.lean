import ActualOldOrdinaryUncutFlatPhysicalRowsCoreUnified432
import ActualOldNativeRegisteredMfOriginalWeightedMass432

/-! Exact bounded lift inclusion of every actual retained short
physical route. No endpoint deduplication or torus shortest-route
substitution. This makes the finite cut an actual restriction of
the original infinite signed-lift coefficient, before subtraction. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualOldNativeBoundedLiftRange432(R:ℕ)(z:LiftVector)
    (hz:∀i,(z i).natAbs≤R):
    ∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z:=by
  let u:Fin 4→Fin (2*R+1):=fun i=>⟨(z i+(R:ℤ)).toNat,by have h:=hz i;omega⟩
  refine ⟨u,?_⟩
  funext i
  have h:=hz i
  change ((z i+(R:ℤ)).toNat:ℤ)-(R:ℤ)=z i
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem actualOldNativeCanonicalShortLiftRange432(R:ℕ)(z:LiftVector)
    (h:(canonicalRoute z).length≤R):
    ∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z:=by
  apply actualOldNativeBoundedLiftRange432
  intro i
  rw [canonicalRoute_length] at h
  exact (Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans h

theorem actualOldNativeMixedShortLiftRange432(L R:ℕ)(hL:0<L)(r z:LiftVector)
    (hr:∀i,(r i).natAbs≤L/2)
    (h:(canonicalRoute (registeredMixedDisplacement L r z)).length≤R):
    ∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z:=by
  apply actualOldNativeBoundedLiftRange432
  intro i
  have hi:((registeredMixedDisplacement L r z) i).natAbs≤R:=by
    rw [canonicalRoute_length] at h
    exact (Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)).trans h
  have ht:((L:ℤ)*z i).natAbs≤R+L/2:=by
    have hle:=Int.natAbs_add_le ((registeredMixedDisplacement L r z) i) (r i)
    rw [show (registeredMixedDisplacement L r z) i+r i=(L:ℤ)*z i by simp [registeredMixedDisplacement]] at hle
    exact hle.trans (Nat.add_le_add hi (hr i))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at ht
  by_contra hh
  have hz:R+1≤(z i).natAbs:=by omega
  have hprod:=Nat.mul_le_mul_left L hz
  have hprod2:R≤L*R:=by nlinarith
  have hhalf:L/2<L:=by omega
  nlinarith

theorem actualOldNativeCutLiftTsumEq432(R:ℕ)(f:LiftVector→ℝ)(P:LiftVector→Prop)[DecidablePred P]
    (hP:∀z,P z→∃u:Fin 4→Fin (2*R+1),boundedLiftVector R u=z):
    (∑'z:LiftVector,if P z then f z else 0)=
      ∑u:Fin 4→Fin (2*R+1),if P (boundedLiftVector R u) then f (boundedLiftVector R u) else 0:=by
  classical
  let s:Finset LiftVector:=Finset.univ.image (boundedLiftVector R)
  have he:(∑'z:LiftVector,if P z then f z else 0)=∑z∈s,if P z then f z else 0:=by
    apply tsum_eq_sum
    intro z hz
    by_cases hp:P z
    · obtain ⟨u,hu⟩:=hP z hp
      exact False.elim (hz (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩))
    · simp [hp]
  rw [he]
  unfold s
  rw [Finset.sum_image]
  intro a ha b hb hab
  exact boundedLiftVector_injective R hab

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedShortLiftRange432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutLiftTsumEq432
