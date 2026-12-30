import SeaFilter.Channel

/-! Transport a filtered diagonal between arbitrary slots while keeping the measured axis fixed. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

theorem insert_move {n : ℕ} [NeZero n] (g : Symmetry n) {i k : Fin 4} {U : Config n}
    (e : g.basis.actOp (forward U i) = forward (g.move U) k) (v : ℝ → ℂ) :
    g.basis.actOp (insert U i v) = insert (g.move U) k v := by
  rw [insert,insert,map_mul,e,move_filter]

def fixedSlot (s : ActualU1ResidualStage) (i : Fin 4) (v : ℝ → ℂ) : ℂ :=
  diagRead s (fun U => insert U i v) ((0,0,0,0),0,0)

variable (i : Fin 4) (v : ℝ → ℂ)
include hs

theorem position (x y : Site s.reference.geometry.n) (l : Fin 4) (a : Fin 3) :
    diagRead s (fun U => insert U i v) (x,l,a) =
      diagRead s (fun U => insert U i v) (y,l,a) := by
  apply on_torus (fun z => diagRead s (fun U => insert U i v) (z,l,a)) _ x y
  intro z ν
  exact diag_exchange hs (translation ν) (fun U => insert U i v) (fun U => insert U i v)
    (axesStep_slot ν z l a) (fun U => insert_move (translation ν) (step_forward ν i U) v)

theorem spin_position (x : Site s.reference.geometry.n) (l : Fin 4) (a : Fin 3) :
    diagRead s (fun U => insert U i v) (x,l,a) =
      diagRead s (fun U => insert U i v) (x,0,a) := by
  apply two_flips (fun k => diagRead s (fun U => insert U i v) (x,k,a)) i _ l
  intro ν e k
  have t := diag_exchange hs (reflection ν) (fun U => insert U i v) (fun U => insert U i v)
    (mirror_slot ν x k a) (fun U => insert_move (reflection ν) (mirror_forward U e.symm) v)
  exact t.trans (position hs i v (reverseSite ν x) x _ _)

theorem each_slot (j : Slot s.reference.geometry.n) :
    diagRead s (fun U => insert U i v) j = fixedSlot s i v := by
  rcases j with ⟨x,l,a⟩
  rw [position hs i v x (0,0,0,0),spin_position hs,fixedSlot,
    hit_read hs,hit_read hs,channel_equal hs]

#print axioms XuGap.SeaFilter.insert_move
#print axioms XuGap.SeaFilter.fixedSlot
#print axioms XuGap.SeaFilter.position
#print axioms XuGap.SeaFilter.spin_position
#print axioms XuGap.SeaFilter.each_slot

end XuGap.SeaFilter
