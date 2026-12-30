import Regularity.PhysicalDepth

/-!
# The ordered original cutoff and period filters with exact fixed test data
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

variable {N : ℕ} {P : ℝ}

variable {t d : ℝ} {φ ψ : Vec → ℝ}

def onBox (p : PatchChoice) (f g : Vec → ℝ) (L c ρ P : ℝ)
    (N M₀ j₀ : ℕ) (Y : Boxes S) :=
  Charts S.period f g ∧ 4*ρ < S.period ∧
  (∀ l j : ℕ, delay N j₀ Y ≤ j → localCertificate p f g L c ρ P N M₀ (Y.fixed l j)) ∧
  ∀ l j : ℕ × ℕ → ℕ, Tendsto j inOrder atTop →
    ∀ᶠ i in inOrder, localCertificate p f g L c ρ P N M₀ (Y.fixed (l i) (j i))

theorem Physical.ordered (w : Physical f g) (p : PatchChoice) (k : 0 < c)
    (z : capBound c N) :
    ∃ L ρ P : ℝ, 0 < L ∧ 0 < ρ ∧ 0 < P ∧ ∃ M₀ j₀ : ℕ, 0 < M₀ ∧
    ∀ᶠ d : ℝ in atTop, ∀ (S : MagneticScales), S.period = d → ∀ Y : Boxes S,
      onBox p f g L c ρ P N M₀ j₀ Y := by
  obtain ⟨L,ρ,P,a,b,h,M₀,j₀,m,r⟩ := w.uniform_depth p k z
  refine ⟨L,ρ,P,a,b,h,M₀,j₀,m,?_⟩
  filter_upwards [w.charts,eventually_gt_atTop (4*ρ)] with d u x S e Y
  subst d
  refine ⟨u,x,r S u x Y,?_⟩
  intro l j t
  exact (t.eventually (eventually_ge_atTop _)).mono fun i y => r S u x Y _ _ y

theorem Physical.running (w : Physical f g) (p : PatchChoice) (k : 0 < c)
    (z : capBound c N) :
    ∃ L ρ P : ℝ, 0 < L ∧ 0 < ρ ∧ 0 < P ∧ ∃ M₀ j₀ : ℕ, 0 < M₀ ∧
    ∀ T : ℝ, ∀ᶠ x : ℝ in atTop, ∀ (S : MagneticScales), S.x = x → ∀ Y : Boxes S,
      ((32*3^Y.i:ℕ):ℝ) ≤ T*blockRadius x →
      onBox p f g L c ρ P N M₀ j₀ Y := by
  obtain ⟨L,ρ,P,a,b,h,M₀,j₀,m,r⟩ := w.ordered p k z
  obtain ⟨D,u⟩ := eventually_atTop.1 r
  refine ⟨L,ρ,P,a,b,h,M₀,j₀,m,fun T => ?_⟩
  filter_upwards [large_period T D] with x a S e Y y
  exact u _ (a S e Y y) S rfl Y

#print axioms XuGap.MagneticGrid.Regularity.onBox
#print axioms XuGap.MagneticGrid.Regularity.Physical.ordered
#print axioms XuGap.MagneticGrid.Regularity.Physical.running

end XuGap.MagneticGrid.Regularity
