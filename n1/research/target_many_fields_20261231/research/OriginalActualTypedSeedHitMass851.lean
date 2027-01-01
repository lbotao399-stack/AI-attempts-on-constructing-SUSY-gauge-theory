import OriginalActualTypedSeedHitCount851
import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual volume-uniform rooted seed gas sum. The possible physical
seed-set family and its complete halo hit were generated above. A factor
q for each actual seed gives the usual geometric numerator, with the
native geometric site count, before the additional ordinary decorations
and connected Ursell tree prices are inserted. -/
namespace XuGap.ActualTypedSeedBall851
open ActualGeneratedSeedGeometry851 ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def allPhysicalHitSeedSets (L:ℕ)(r:ℝ)(x:NativeSite m):Finset (Finset (AllSeed n m)):=by
  classical
  exact Finset.univ.powerset.filter fun S=>
    ((seedOverlapGraph L r).induce (↑S:Set (AllSeed n m))).Connected ∧
    ∃s∈S,x∈possibleSeedHalo L r s

theorem actualHitFiber (L:ℕ)(r:ℝ)(x:NativeSite m)(j:ℕ):
    (allPhysicalHitSeedSets (n:=n) L r x).filter (fun S=>S.card-1=j)=
      actualHitSeedSets (n:=n) L r x (j+1):=by
  classical
  ext S
  unfold allPhysicalHitSeedSets actualHitSeedSets
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hm,hconn,h⟩,hj⟩
    have hpos:0<S.card:=Finset.card_pos.mpr (by obtain ⟨s,hs,_⟩:=h;exact ⟨s,hs⟩)
    exact ⟨hm,by omega,hconn,h⟩
  · rintro ⟨hm,hj,hconn,h⟩
    exact ⟨⟨hm,hconn,h⟩,by omega⟩

theorem actualRootedSeedMass (L:ℕ)(hL:0<L)(hn:n=L*m)(r:ℝ)(hr:0≤r)(x:NativeSite m)
    (q:ℝ)(hq:0≤q)(hsmall:(seedBoundNat L (1000*r+4):ℝ)^2*q<1):
    (∑S∈allPhysicalHitSeedSets (n:=n) L r x,q^S.card)≤
      (seedBoundNat L (500*r+2):ℝ)*q/(1-(seedBoundNat L (1000*r+4):ℝ)^2*q):=by
  classical
  let T:=allPhysicalHitSeedSets (n:=n) L r x
  let A:ℝ:=seedBoundNat L (500*r+2)
  let D:ℝ:=seedBoundNat L (1000*r+4)
  let N:=Fintype.card (AllSeed n m)
  have hm:∀S∈T,S.card-1∈Finset.range (N+1):=by
    intro S hS
    exact Finset.mem_range.mpr (by have h:=Finset.card_le_univ S;change S.card-1<Fintype.card (AllSeed n m)+1;omega)
  have hsum:(∑ S∈T,q^S.card)=∑j∈Finset.range (N+1),∑S∈actualHitSeedSets (n:=n) L r x (j+1),q^S.card:=by
    calc
      _=∑j∈Finset.range (N+1),∑S∈T.filter (fun S=>S.card-1=j),q^S.card:=
        (Finset.sum_fiberwise_of_maps_to hm _).symm
      _=_:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [actualHitFiber]
  rw [hsum]
  have hj(j:ℕ):(∑ S∈actualHitSeedSets (n:=n) L r x (j+1),q^S.card)≤A*q*(D^2*q)^j:=by
    have he:∀S∈actualHitSeedSets (n:=n) L r x (j+1),S.card=j+1:=fun S hS=>(Finset.mem_filter.mp hS).2.1
    have hsum' :(∑ S∈actualHitSeedSets (n:=n) L r x (j+1),q^S.card)=
      ((actualHitSeedSets (n:=n) L r x (j+1)).card:ℝ)*q^(j+1):=by
      calc
        _=∑ S∈actualHitSeedSets (n:=n) L r x (j+1),q^(j+1):=
          Finset.sum_congr rfl (fun S hS=>by rw [he S hS])
        _=_:=by rw [Finset.sum_const,nsmul_eq_mul]
    rw [hsum']
    have hcount:=actualHitSeedCount (n:=n) L hL hn r hr x (j+1) (by omega)
    have hc:((actualHitSeedSets (n:=n) L r x (j+1)).card:ℝ)≤A*D^(2*(j+1)-2):=by
      have hc' :((actualHitSeedSets (n:=n) L r x (j+1)).card:ℝ)≤(seedBoundNat L (500*r+2):ℝ)*(seedBoundNat L (1000*r+4):ℝ)^(2*(j+1)-2):=by exact_mod_cast hcount
      simpa [A,D] using hc'
    calc
      _≤(A*D^(2*(j+1)-2))*q^(j+1):=mul_le_mul_of_nonneg_right hc (pow_nonneg hq _)
      _=A*q*(D^2*q)^j:=by rw [show 2*(j+1)-2=2*j by omega,pow_mul,mul_pow,pow_succ];ring
  calc
    _≤∑j∈Finset.range (N+1),A*q*(D^2*q)^j:=Finset.sum_le_sum fun j _=>hj j
    _=A*q*(∑j∈Finset.range (N+1),(D^2*q)^j):=by rw [Finset.mul_sum]
    _≤A*q*(∑'j:ℕ,(D^2*q)^j):=mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one (by positivity) hsmall).sum_le_tsum _ (fun i _=>pow_nonneg (by positivity) i)) (by positivity)
    _=_:=by rw [tsum_geometric_of_lt_one (by positivity) hsmall];rfl

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.actualHitFiber
#print axioms XuGap.ActualTypedSeedBall851.actualRootedSeedMass
