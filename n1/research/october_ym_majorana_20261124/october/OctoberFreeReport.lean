-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Train.Miracles
import YM.UVExtension.Free.Lease

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.UVExtension
open Filter
open scoped Topology

/-- The chosen free horizon already pays every published metric and tower
    row price. Its entrywise limits therefore satisfy the original
    `Received` estimates on every strict interior exponential width. -/
theorem amplified_report {G : Gauge} {a : Levels G} (H : Precision.Horizon a)
    (X : Precision.MapPrices) (ready : H.Suffices X) (limits : Next.Free.Amplify H) :
    Free.Report H X := by
  constructor
  · intro i
    obtain ⟨diag,hd⟩ := limits.diagonal i
    obtain ⟨dual,hdu⟩ := limits.dual i
    obtain ⟨metric,hm⟩ := limits.metric i
    obtain ⟨inverse,hi⟩ := limits.inverse i
    obtain ⟨roots,hr⟩ := limits.roots i
    have bounds := (eventually_ge_atTop i).mono (fun N hN => ready.rows N i hN)
    refine ⟨⟨diag,dual,metric,inverse,roots⟩,?_,?_,?_,?_,?_⟩
    · exact Free.reported hd (bounds.mono fun N b => b.1)
    · exact Free.reported hdu (bounds.mono fun N b => b.2.2.2.2)
    · exact Free.reported hm (bounds.mono fun N b => b.2.1)
    · exact Free.reported hi (bounds.mono fun N b => b.2.2.1)
    · exact Free.reported hr (bounds.mono fun N b => b.2.2.2.1)
  intro i
  obtain ⟨A0,ha⟩ := limits.prediction i
  obtain ⟨T,ht⟩ := limits.T i
  obtain ⟨mf,hf⟩ := limits.mf i
  obtain ⟨mn,hn⟩ := limits.mn i
  obtain ⟨o,ho⟩ := limits.o i
  have bounds := (eventually_gt_atTop i).mono (fun N hN => ready.costs N i hN)
  refine ⟨⟨A0,T,mf,mn,o⟩,?_,?_,?_,?_,?_⟩
  · exact Free.reported ha (bounds.mono fun N b => (b.2.2.2 [] (Nat.zero_le _)).1)
  · exact Free.reported ht (bounds.mono fun N b => (b.2.2.2 [] (Nat.zero_le _)).2)
  · exact Free.reported hf (bounds.mono fun N b => b.2.2.1)
  · exact Free.reported hn (bounds.mono fun N b => b.1)
  · exact Free.reported ho (bounds.mono fun N b => b.2.1)


end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.amplified_report
