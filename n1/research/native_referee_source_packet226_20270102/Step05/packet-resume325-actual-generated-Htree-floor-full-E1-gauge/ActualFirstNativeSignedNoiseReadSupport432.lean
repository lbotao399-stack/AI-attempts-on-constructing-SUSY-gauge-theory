import ActualFirstNativeSignedQ1GaugeUltra432

/-! Actual complete signed hard physical read roster of one original
noise linear Q1 row. Nonzero row requires some true raw stored read,
and row size bound comes from its actual protected path lengths. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeGroupedPathPrice851
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeSignedNoiseRawReads432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(e:Link M.val):Finset (Link (N*2).val):=by
  classical
  exact (actualFirstNativeRecordRawHardReads432 N cutF cutN (actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e)).image
    (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h)

theorem actualFirstNativeSignedQ1LocalReadBound432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (A:ActualFirstNativePotential432 (N*2).val)(Kpair:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hLen:∀x u o,(actualOrderedLiftRoute o ((S h).lift u-(S h).lift x)).length≤Kpair)
    (hRead:∀q∈actualFirstNativeSignedNoiseRawReads432 N M L J hL hNM cutF cutN S h e,|A (q,c)|≤δ):
    |actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c|≤(4*(Kpair:ℝ)+(L:ℝ))*(2*δ):=by
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM e
  let As:Cochain (N*2).val:=fun q=>actualFirstNativeSignedHardPotential432 N cutF (cutN+1) h A (q,c)
  change |actualFirstReferenceNativeHardQ1432 N cutF cutN D As|≤_
  apply actualFirstReferenceNativeHardQ1LocalBound432 N cutF cutN hL D As Kpair δ hδ hLen
  intro q hq
  have h:=hRead (actualFirstSignedFineNativeStored432 N cutF (cutN+1) h q)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  unfold As actualFirstNativeSignedHardPotential432
  split_ifs <;> simpa using h

theorem actualFirstNativeSignedQ1NonzeroRead432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(e:Link M.val)(c:Fin 3)
    (A:ActualFirstNativePotential432 (N*2).val)(Kpair:ℕ)
    (hLen:∀x u o,(actualOrderedLiftRoute o ((S h).lift u-(S h).lift x)).length≤Kpair)
    (hQ:actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S h A e c≠0):
    ∃q∈actualFirstNativeSignedNoiseRawReads432 N M L J hL hNM cutF cutN S h e,A (q,c)≠0:=by
  classical
  by_contra! hz
  apply hQ
  have h:=actualFirstNativeSignedQ1LocalReadBound432 N M L J hL hNM cutF cutN S h e c A Kpair 0 le_rfl hLen
    (fun q hq=>by rw [hz q hq,abs_zero])
  simp only [mul_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedQ1LocalReadBound432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedQ1NonzeroRead432
