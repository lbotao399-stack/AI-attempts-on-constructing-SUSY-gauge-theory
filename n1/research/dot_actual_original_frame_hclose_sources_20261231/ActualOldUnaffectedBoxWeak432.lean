import ActualOldSignedAffectedWitnessCount432
import ActualOldSignedBoxPhysicalIncident432
import ActualOldRegisteredBoxColumnPrice432

/-! True original unaffected coarse face and nearby actual weak patch:
no very-large physical source within D in the same signed chart.
Actual Box and boundary radius fit inside D, so every source in its
finite physical Box is ≤T. Original (10.5) then gives coarse chord
≤T times actual fixed-L Box cardinal price. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable (Xh:I)(L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (Ac:Finset C)(D:ℕ)(T:ℝ)

theorem actualOldUnaffectedPhysicalReadWeak432(q:C)(hq:q∈Ac)
    (hUnaff:q∉actualOldSignedAffectedFace432 Xh L cutF cutC h Ac D T):
    (∀p:F,dist (actualOldSignedCoarseAnchor432 cutC h q.1)
      (actualOldSignedFineAnchor432 (M:=M) L cutF h p.1)≤(D:ℝ)→chord (Xh.fineGroup p)≤T)∧
    (∀b:B,dist (actualOldSignedCoarseAnchor432 cutC h q.1)
      (actualOldSignedCoarseAnchor432 cutC h b.1)≤(D:ℝ)→chord (Xh.noiseGroup b)≤T):=by
  constructor
  · intro p hp
    by_contra! hs
    exact hUnaff (Finset.mem_filter.mpr ⟨hq,Or.inl ⟨p,hs,by exact_mod_cast hp⟩⟩)
  · intro b hb
    by_contra! hs
    exact hUnaff (Finset.mem_filter.mpr ⟨hq,Or.inr ⟨b,hs,by exact_mod_cast hb⟩⟩)

theorem actualOldUnaffectedNearbyCoarseWeak432(q z:C)(hq:q∈Ac)
    (hUnaff:q∉actualOldSignedAffectedFace432 Xh L cutF cutC h Ac D T)
    (d:ℝ)(hd:dist (actualOldSignedCoarseAnchor432 cutC h q.1)
      (actualOldSignedCoarseAnchor432 cutC h z.1)≤d)
    (R:ℕ)(hR:d+R≤(D:ℝ))(hR2:d+2≤(D:ℝ))
    (hL:0<L)(hNM:N.val=L*M.val)(hodd:2*((L-1)/2)=L-1)
    (k:ℝ)(hk:0≤k)(hT:0≤T)
    (hBox:chord (Xh.coarseGroup z)≤
      fineBoxValue Xh (actualOldRegisteredFineBox432 L R) k (z,0)+
      noiseBoxValue Xh actualOldCoarseBoundarySet432 (z,0)):
    chord (Xh.coarseGroup z)≤T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)+4):=by
  obtain ⟨hf,hb⟩:=actualOldUnaffectedPhysicalReadWeak432 Xh L cutF cutC h Ac D T q hq hUnaff
  have hF:∀p∈actualOldRegisteredFineBox432 L R z,chord (Xh.fineGroup p)≤T:=by
    intro p hp
    apply hf p
    exact (dist_triangle _ (actualOldSignedCoarseAnchor432 cutC h z.1) _).trans
      ((add_le_add hd (actualOldSignedFineBoxAnchorDist432 cutF cutC h L R hL hNM hodd z p hp)).trans hR)
  have hB:∀b∈actualOldCoarseBoundarySet432 z,chord (Xh.noiseGroup b)≤T:=by
    intro b hb'
    apply hb b
    exact (dist_triangle _ (actualOldSignedCoarseAnchor432 cutC h z.1) _).trans
      ((add_le_add hd (actualOldSignedBoundaryNoiseDist432 cutC h z b hb')).trans hR2)
  have hcf:((actualOldRegisteredFineBox432 L R z).card:ℝ)≤6*(L:ℝ)^4*(2*(R:ℝ)+1)^4:=by
    exact_mod_cast actualOldRegisteredFineBoxCard432 L R hL hNM z
  have hcb:((actualOldCoarseBoundarySet432 z).card:ℝ)≤4:=by
    exact_mod_cast (Finset.card_image_le.trans (by simp): (actualOldCoarseBoundarySet432 z).card≤4)
  have h1:fineBoxValue Xh (actualOldRegisteredFineBox432 L R) k (z,0)≤
      T*(k*(6*(L:ℝ)^4*(2*(R:ℝ)+1)^4)):=by
    unfold fineBoxValue
    have hh:=Finset.sum_le_sum (s:=actualOldRegisteredFineBox432 L R z)
      (fun p hp=>mul_le_mul_of_nonneg_left (hF p hp) hk)
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hcf (mul_nonneg hk hT)]
  have h2:noiseBoxValue Xh actualOldCoarseBoundarySet432 (z,0)≤T*4:=by
    unfold noiseBoxValue
    have hh:=Finset.sum_le_sum (s:=actualOldCoarseBoundarySet432 z) hB
    simp [Finset.sum_const,nsmul_eq_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hcb hT]
  linarith

end
end Step17Source.Occupied.Marked
