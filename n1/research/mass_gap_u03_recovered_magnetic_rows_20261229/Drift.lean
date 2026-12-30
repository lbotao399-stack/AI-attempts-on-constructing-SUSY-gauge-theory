import Recovered.Coordinates
import MeshUnit

/-! Only local increments of the actual translated pair are tested along a finer ordered filter. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}


def centerRead (L : Micro S) (m : ℕ) (x : MagCoord × MagCoord) :=
  testPair L (meshCell (m+3) x.1) (meshCell (m+3) x.2)

def aligned (z₀ : SectorLimits F I) (D : Filter (ℕ × ℕ))
    (m : ℕ) (x y : MagCoord × MagCoord) :=
  Tendsto (fun t => centerRead (z₀.stage t) m x - centerRead (z₀.stage t) m y)
    D (𝓝 0)

theorem aligned.refl (z₀ : SectorLimits F I) (D : Filter (ℕ × ℕ)) (m : ℕ)
    (x : MagCoord × MagCoord) : aligned z₀ D m x x := by
  simp only [aligned,sub_self]
  exact tendsto_const_nhds

theorem aligned.symm (h : aligned z₀ D m x y) : aligned z₀ D m y x := by
  unfold aligned at *
  simpa only [neg_sub,neg_zero] using h.neg

theorem aligned.trans (h : aligned z₀ D m x y) (e : aligned z₀ D m y z) :
    aligned z₀ D m x z := by
  unfold aligned at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add e

def translations (z₀ : SectorLimits F I) (D : Filter (ℕ × ℕ)) :=
  ∀ x ∈ offPeriods, ∃ U ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ U, aligned z₀ D m y x

theorem connected_shift (a : translations z₀ D) (u : x ∈ offPeriods) (v : y ∈ offPeriods) :
    ∀ᶠ m in atTop, aligned z₀ D m x y := by
  letI := isPreconnected_iff_preconnectedSpace.mp offPeriods_connected.isPreconnected
  let g : offPeriods → Prop := fun w => ∀ᶠ m in atTop, aligned z₀ D m w.val y
  have q : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro w
    obtain ⟨U,p,h⟩ := a _ w.property
    have b := (continuous_subtype_val.tendsto w).eventually (eventually_mem_set.mpr p)
    filter_upwards [b] with z e
    apply propext
    exact ⟨fun i => (h.and i).mono fun _ t => (t.1 _ e).symm.trans t.2,
      fun i => (h.and i).mono fun _ t => (t.1 _ e).trans t.2⟩
  have i : g ⟨y,v⟩ := Eventually.of_forall fun _ => aligned.refl _ _ _ _
  exact (q.apply_eq_of_preconnectedSpace ⟨y,v⟩ ⟨x,u⟩).mp i

#print axioms XuGap.MagneticGrid.Recovered.centerRead
#print axioms XuGap.MagneticGrid.Recovered.aligned
#print axioms XuGap.MagneticGrid.Recovered.aligned.refl
#print axioms XuGap.MagneticGrid.Recovered.aligned.symm
#print axioms XuGap.MagneticGrid.Recovered.aligned.trans
#print axioms XuGap.MagneticGrid.Recovered.translations
#print axioms XuGap.MagneticGrid.Recovered.connected_shift

end XuGap.MagneticGrid.Recovered
end
