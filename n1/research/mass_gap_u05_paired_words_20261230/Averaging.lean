import PairedWords.AverageBound
import PairedWords.GridReflection

/-! Reflection positivity survives the cell average at the prescribed periods. No uniform prior estimate for translated tests is assumed. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}

def GridStar (D : Notes tr) (i N : ℕ) (μ : Fin 4) (V : Label) : Prop :=
  ∀ f : Test, D.z i N (D.θ μ V) (shiftT (delta tr μ N) (reflT μ f)) =
    conj (D.z i N V (shiftT (delta tr μ N) f))

structure CellData (D : Notes tr) (i : ℕ) (μ : Fin 4) (z : ScalarMap) (R : ℝ) : Prop where
  source : ∀ V ∈ D.G, ScalarRegular D i V
  target : ∀ V ∈ D.G, ScalarRegular (resetScalar D z) i V
  finite : ∀ V ∈ D.G, ∀ᶠ N in atTop,
    CellAverage D z i N V R ∧ GridStar D i N μ V ∧ GridStar (resetScalar D z) i N μ V

theorem CellData.bounded (h : CellData D i μ z R) (g : OnGrid D i μ)
    (hr : 0 < R) (hs : 8 * R < tr.side i) (hd : 0 < δ) :
    BoundedChange D i μ δ z := by
  constructor
  · rintro ⟨V,f⟩ hf
    have hv := (strict_mark.mp hf).1
    exact g.change_bound (h.source V hv) (h.target V hv) hr hs
      ((h.finite V hv).mono fun _ hN => hN.1) hd hf
  · rintro ⟨V,f⟩ hf
    apply tendsto_const_nhds.congr'
    filter_upwards [h.finite V (strict_mark.mp hf).1] with N hN
    have hw := hN.2.2 f
    have hv := hN.2.1 f
    simp only [resetScalar] at hw
    simp only [changeOn,shiftM,reflM,hw,hv,map_sub,sub_self]

theorem OnGrid.average (g : OnGrid D i μ) (h : CellData D i μ z R)
    (hr : 0 < R) (hs : 8 * R < tr.side i) : OnGrid (resetScalar D z) i μ :=
  g.adjust (fun _ hd => (h.bounded g hr hs hd).compatible)

theorem averaged_reflection (h : Conventions D) (hr : 0 < R)
    (hc : ∀ᶠ i in atTop, ∀ μ, ∃ z₀, AtPeriod (resetScalar D z₀) i μ ∧
      CellData (resetScalar D z₀) i μ D.z R) : ReflectionPositiveO D := by
  refine grid_reflection h ?_ ?_
  · filter_upwards [hc] with i hi N V hv
    obtain ⟨_,_,h₁⟩ := hi 0
    exact (h₁.target V hv N).2
  · filter_upwards [hc,tr.side_lim.eventually (eventually_gt_atTop (8 * R))] with i hi hs μ
    obtain ⟨z₀,c,d⟩ := hi μ
    exact c.on_grid.average d hr hs

#print axioms PairedWords.GridStar
#print axioms PairedWords.CellData
#print axioms PairedWords.CellData.bounded
#print axioms PairedWords.OnGrid.average
#print axioms PairedWords.averaged_reflection

end PairedWords
end
