import ActualOldPrincipalTwoOpenCover432

/-! Exact ORIGINAL signed projected moment cancellation in the
full old principal two-open COVER reading. Two moments remove
constant and first differences BEFORE any positive remainder
bound. Absolutely summable full physical coefficient streams
are the premises paired to the original analytic end prices;
no finite cut is asserted to have the same zero moments. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (k:LiftVector→Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ)
local notation "J" => actualOldCoverProjectedTwoLeg432 hs k

/-- One actual spin-color matrix entry of the full projected
incoming translation kernel and actual cumulative hole read.
Moments are on the WHOLE lifted signed projected kernel. -/
theorem actualOldTwoOpenHoleMomentSubtract432
    (x Y:LiftVector)(i j b:ActualOldSpinColor432)
    (hJ:Summable (fun z:LiftVector=>J z i j))
    (h0:(∑'z:LiftVector,J z i j)=0)
    (hFirst:∀μ:Fin 4,Summable (fun z:LiftVector=>J z i j*(z μ:ℂ)))
    (h1:∀μ:Fin 4,(∑'z:LiftVector,J z i j*(z μ:ℂ))=0)
    (hTerm:Summable (fun z:LiftVector=>J z i j*
      actualOldCoverHoleRead432 hs s (x+z) Y j b)):
    (∑'z:LiftVector,J z i j*actualOldCoverHoleRead432 hs s (x+z) Y j b)=
      ∑'z:LiftVector,J z i j*actualOldCoverHoleRemainder432 hs s x z Y j b:=by
  let c:=actualOldCoverHoleRead432 hs s x Y j b
  let e:=fun μ:Fin 4=>actualOldCoverHoleRead432 hs s (x+actualOldCoverUnit432 μ) Y j b-c
  let f:=fun z:LiftVector=>J z i j*actualOldCoverHoleRead432 hs s (x+z) Y j b
  let g:=fun z:LiftVector=>J z i j*c
  let r:=fun μ:Fin 4=>fun z:LiftVector=>J z i j*(z μ:ℂ)*e μ
  have hg:Summable g:=hJ.mul_right c
  have hr:∀μ:Fin 4,Summable (r μ):=fun μ=>(hFirst μ).mul_right _
  have hgz:(∑'z,g z)=0:=by simp [g,tsum_mul_right,h0]
  have hrz:∀μ:Fin 4,(∑'z,r μ z)=0:=by
    intro μ
    simp [r,tsum_mul_right,h1 μ]
  have hR:Summable (fun z=>r 0 z+r 1 z+r 2 z+r 3 z):=
    (((hr 0).add (hr 1)).add (hr 2)).add (hr 3)
  have hRz:(∑'z,r 0 z+r 1 z+r 2 z+r 3 z)=0:=by
    rw [tsum_add ((hr 0).add (hr 1) |>.add (hr 2)) (hr 3),
      tsum_add ((hr 0).add (hr 1)) (hr 2),tsum_add (hr 0) (hr 1)]
    simp [hrz]
  have he:(fun z:LiftVector=>J z i j*actualOldCoverHoleRemainder432 hs s x z Y j b)=
      fun z=>f z-g z-(r 0 z+r 1 z+r 2 z+r 3 z):=by
    funext z
    simp [actualOldCoverHoleRemainder432,f,g,r,e,c,Fin.sum_univ_four]
    ring
  rw [he,tsum_sub (hTerm.sub hg) hR,tsum_sub hTerm hg,hgz,hRz]
  ring

/-- Actual complete flat inherited graph derivative reading
for one coarse output spin-color pair. The actual particle
bank already has coarse-to-fine (adjoint end) orientation.
No constant or first-moment substitution on an individual
raw assignment: the source k was fully aligned and grouped. -/
def actualOldTwoOpenCoverRead432 (Y:LiftVector)(a b:ActualOldSpinColor432):ℂ:=
  ∑'x:LiftVector,∑i:ActualOldSpinColor432,∑j:ActualOldSpinColor432,
    actualOldCoverParticleRead432 hs s 0 x a i*
      (∑'z:LiftVector,J z i j*actualOldCoverHoleRead432 hs s (x+z) Y j b)

theorem actualOldTwoOpenCoverRead_momentSubtract432
    (Y:LiftVector)(a b:ActualOldSpinColor432)
    (hJ:∀i j,Summable (fun z:LiftVector=>J z i j))
    (h0:∀i j,(∑'z:LiftVector,J z i j)=0)
    (hFirst:∀i j (μ:Fin 4),Summable (fun z:LiftVector=>J z i j*(z μ:ℂ)))
    (h1:∀i j (μ:Fin 4),(∑'z:LiftVector,J z i j*(z μ:ℂ))=0)
    (hTerm:∀x i j,Summable (fun z:LiftVector=>J z i j*
      actualOldCoverHoleRead432 hs s (x+z) Y j b)):
    actualOldTwoOpenCoverRead432 hs s k Y a b=
    ∑'x:LiftVector,∑i:ActualOldSpinColor432,∑j:ActualOldSpinColor432,
      actualOldCoverParticleRead432 hs s 0 x a i*
        (∑'z:LiftVector,J z i j*actualOldCoverHoleRemainder432 hs s x z Y j b):=by
  unfold actualOldTwoOpenCoverRead432
  apply tsum_congr
  intro x
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [actualOldTwoOpenHoleMomentSubtract432 hs s k x Y i j b
    (hJ i j) (h0 i j) (hFirst i j) (h1 i j) (hTerm x i j)]

end
end Step17Source.Occupied.Marked
