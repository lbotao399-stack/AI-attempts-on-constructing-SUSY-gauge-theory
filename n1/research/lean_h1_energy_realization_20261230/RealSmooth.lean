import RealAttain
import RealMoments

/-!
# Realization in the common smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

theorem smooth_law : SmoothLaw := by
  intro T h e p q ν
  have r := attainable h e p q ν
  constructor
  · rintro ⟨x,w⟩
    have k := r.mp ⟨x.val,w⟩
    exact ⟨k.1,(smooth h _ _ w).mp x.property,k.2⟩
  · rintro ⟨i,m,t⟩
    obtain ⟨x,w⟩ := r.mpr ⟨i,t⟩
    exact ⟨⟨x,(smooth h x _ w).mpr m⟩,w⟩

#print axioms GoT.Realization.smooth_law
end GoT.Realization
