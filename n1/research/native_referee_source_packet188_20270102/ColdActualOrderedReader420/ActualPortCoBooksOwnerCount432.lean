import YM.CF.Cubes.Pavilion
import YM.CF.Lattice.Tenant
/-! True original full-log coefficient owner roster 'lands': all
old cubes whose literal room reads the chosen native parent site.
Use source full_r, room_span and distance_addr_iff, before-period
fixed radius two. No arbitrary support/count callback. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Tenant YM.CF.Branch YM.Lattice Finset
noncomputable section
set_option maxHeartbeats 650000
variable {m B:Side}
theorem actualPortCoBooksOwnerCount432(x:Site (Domain m B)):
    ((lands m B x).card:ℝ)≤16*((2:ℝ)+1)^4:=by
  obtain ⟨a,ha,_⟩:=full_r m B x
  have hsub:lands m B x⊆bay (terr (GridN m)) a 2:=by
    intro j hj
    rw [bay_mem]
    change separation a j≤2
    apply (distance_addr_iff (B:=B) a j 2).mpr
    have hb:=room_span ((mem_filter.mp hj).2)
    have h:=room_span ha
    calc
      _≤separation (address m B a) x+separation x (address m B j):=separation_triangle _ _ _
      _≤B.val*2:=by rw [separation_comm (address m B a) x];omega
  exact (show ((lands m B x).card:ℝ)≤(bay (terr (GridN m)) a 2).card from by exact_mod_cast card_le_card hsub).trans (Tenant.reach a 2)
end
end Paper
#print axioms Paper.actualPortCoBooksOwnerCount432
