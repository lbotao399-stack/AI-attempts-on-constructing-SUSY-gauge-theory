import LoOriginClaim
import LoCompactTurn
import LoLocalChart
import LoSeedWords
import LoReflectEnd

/-!
# A small dense family determines the local boost on every compact word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open GoT GoT.Theory LorentzFirst
namespace LorentzRaw

theorem origin : OriginClaim := by
  intro T W K P m f h w j i
  obtain ⟨δ,p,u⟩ := compact_turn m j i
  obtain ⟨G,e,c,g⟩ := local_chart m f p u
  have d := LorentzReflect.pairings (all_tests m f h g)
  refine ⟨i,δ/2/2,half_pos (half_pos p),continuation T G,holomorphic c (half_pos p) d,?_⟩
  intro t ht
  rw [real_axis,imaginary_axis,e]
  exact ⟨(g t (by linarith)).1,(g t (by linarith)).2,rfl⟩

#print axioms LorentzRaw.origin
end LorentzRaw
