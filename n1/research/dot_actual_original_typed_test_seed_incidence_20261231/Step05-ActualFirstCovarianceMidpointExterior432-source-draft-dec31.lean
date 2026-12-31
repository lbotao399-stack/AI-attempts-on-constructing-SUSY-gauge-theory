import Step05ActualFirstGlobalCovarianceReceiver432
import Mathlib.Algebra.Order.Floor.Ring

/-! Actual first raw midpoint window radius floor(Lr/5).
True compound parent distance bounds doubled raw midpoint
distance by 4L(d+1), including literal odd hard residue and
native centered cut; body of geometric relation separately
registered. This receiver discharges exact r/25 exterior once
that same physical relation holds. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def ActualFirstMidpointParentBound432 :Prop:=
  ∀i j:FineCol N,
    (nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1):ℝ)≤
      4*(L:ℝ)*(actualFirstCompoundColumnDist432 N M L cutN i j+1)

theorem actualFirstCovarianceMidpointExterior432
    (r:ℝ)(hL:0<L)(hr:100≤r)
    (hMid:ActualFirstMidpointParentBound432 N M L cutN)
    (i j:FineCol N)
    (hj:j∉(compoundFullWindowRoster N ⌊(L:ℝ)*r/5⌋₊).patch i):
    r/25≤actualFirstCompoundColumnDist432 N M L cutN j i:=by
  classical
  let R:=⌊(L:ℝ)*r/5⌋₊
  have ht:0≤(L:ℝ)*r/5:=by positivity
  have hj':R<nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1):=by
    change j∉actualFineMidWindow N R i.1 at hj
    simpa [actualFineMidWindow,not_le] using hj
  have hfloor:(L:ℝ)*r/5<(R:ℝ)+1:=Nat.lt_floor_add_one _
  have hmidLower:(L:ℝ)*r/5<
      (nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1):ℝ):=by
    have hc:(R:ℝ)+1≤
      (nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1):ℝ):=by
      exact_mod_cast hj'
    exact hfloor.trans_le hc
  have hUp:=hMid i j
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have he:r/20<actualFirstCompoundColumnDist432 N M L cutN i j+1:=by
    have hh:4*(L:ℝ)*(r/20)<
        4*(L:ℝ)*(actualFirstCompoundColumnDist432 N M L cutN i j+1):=by
      convert hmidLower.trans_le hUp using 1 <;> ring
    exact lt_of_mul_lt_mul_left hh (by positivity)
  have hs:actualFirstCompoundColumnDist432 N M L cutN j i=
      actualFirstCompoundColumnDist432 N M L cutN i j:=by
    unfold actualFirstCompoundColumnDist432
    exact dist_comm _ _
  rw [hs]
  linarith
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCovarianceMidpointExterior432
