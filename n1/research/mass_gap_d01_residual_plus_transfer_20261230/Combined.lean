import MassLift.UnitControl
import MassLift.Simultaneous
import LatticeDag.Xi

/-! A common thinning for ordinary and magnetic words, allowing each test its own cutoff. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem torus_control (h : LatticeDag.Xi.PeriodicBound X) (G : Set Label) :
    RegionControl (wordArray X.corr) G (window X.d) (torusRelation X.d) := by
  intro k V _ K hk
  exact h k V K hk.1 fun f hf =>
    (torus_region X.d_pos f).2 (shrink_region hk hf)

theorem combined {B G : Set Label} (hb : B.Countable)
    (hB : Submodule.span ℂ B = ⊤) (hG : Submodule.span ℂ G = ⊤)
    (a : UnitControl P.R G) (b : LatticeDag.Xi.PeriodicBound X)
    (sa : Separate (wordArray (corrA P.R))) (sp : Separate (wordArray X.corr))
    (s : Selection P.R) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ LatticeDag.Xi.Converges X s q e := by
  obtain ⟨q,e,hq,he,ha,hp⟩ := simultaneous hb hB hG
    isOpen_univ ordinary_open (window_open X.d) (torus_open X.d)
    sa sp (ordinary_control a) (torus_control b G) s.hp s.hc
  exact ⟨q,e,hq,he,ordinary_limit (P := P) ha,torus_limit hp⟩

#print axioms MassLift.torus_control
#print axioms MassLift.combined

end MassLift
end
