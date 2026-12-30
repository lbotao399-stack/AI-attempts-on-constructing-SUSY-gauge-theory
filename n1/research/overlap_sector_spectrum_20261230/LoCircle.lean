import LoDisplacement
import LoLocalChart
import LoSeedWords

/-!
# A bounded positive word admits a full circle of local analytic tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzReflect
namespace LorentzRaw

theorem circles : CircleClaim := by
  intro T W K P m f h w i
  obtain ⟨c,δ,p,q,u⟩ := around m w
  have g (a : ℝ) : Positive P (circle P w c a) := by
    simpa only [m.turn_zero] using u a 0 (by simpa using q)
  refine ⟨c,p,g,start m f i p,?_,?_⟩
  · intro a
    dsimp only
    rw [circle_period m,m.spin _ (g a)]
    split
    · right; rfl
    · left; rfl
  · intro a
    obtain ⟨G,e,j,r⟩ := local_chart m f q (u a)
    refine ⟨δ/2,half_pos q,G,e,j,all_tests m f h r,?_⟩
    intro t ht
    rw [(r t ht).2]
    exact displacement m f p (r t ht).1

#print axioms LorentzRaw.circles
end LorentzRaw
