import RimVector
import RimMeasure
import RimFade
import RimDephase
import RimHeat

/-!
# No countable family supplies a subexponential prefactor for all smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem normalized : HeatReading := factor

theorem obstruction : Obstruction := by
  intro T s e he best h hh r hr
  obtain ⟨ν,m,z,q⟩ := slow e hh hr
  obtain ⟨v,l,a,o⟩ := realize s he best m z
  exact ⟨v,ν,l,a,o,z,fading s e he best v ν l o,q⟩

theorem full : Exact := ⟨Realization.full,fading,obstruction⟩

#print axioms GoT.SlowEdge.normalized
#print axioms GoT.SlowEdge.obstruction
#print axioms GoT.SlowEdge.full
end GoT.SlowEdge
