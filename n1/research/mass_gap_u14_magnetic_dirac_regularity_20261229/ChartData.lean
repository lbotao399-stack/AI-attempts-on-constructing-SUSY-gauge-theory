import Regularity.PhysicalSupport
import Regularity.PhysicalFloor
import Regularity.PeriodCell

/-!
# One physical pair of smooth compactly supported nonnegative insertions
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

structure Physical (f g : Vec → ℝ) : Prop where
  left : ContDiff ℝ ∞ f
  right : ContDiff ℝ ∞ g
  first : HasCompactSupport f
  second : HasCompactSupport g
  fpos : ∀ x, 0 ≤ f x
  gpos : ∀ x, 0 ≤ g x
  f₀ : ∃ x, 0 < f x
  g₀ : ∃ x, 0 < g x
  apart : Disjoint (tsupport f) (tsupport g)

structure Charts (d : ℝ) (f g : Vec → ℝ) : Prop where
  pos : 0 < d
  fit₁ : fits d f
  fit₂ : fits d g
  left : ContDiff ℝ ∞ (periodize d f)
  right : ContDiff ℝ ∞ (periodize d g)
  left_shift : isPeriodic (periodize d f)
  right_shift : isPeriodic (periodize d g)
  left_pos : ∀ y, 0 ≤ periodize d f y
  right_pos : ∀ y, 0 ≤ periodize d g y
  separated : tsupport (periodize d f) ×ˢ tsupport (periodize d g) ⊆ offPeriods
  volume_eq : d^8 * (∫ y, periodize d f y ∂unitMeasure) * (∫ y, periodize d g y ∂unitMeasure) =
    (∫ x, f x) * ∫ x, g x

theorem Physical.charts (w : Physical f g) :
    ∀ᶠ d : ℝ in atTop, Charts d f g := by
  filter_upwards [fits.eventually w.first,fits.eventually w.second,eventually_gt_atTop 0]
    with d a b v
  exact ⟨v,a,b,periodize_smooth v a w.left,periodize_smooth v b w.right,
    periodic_lift _ _,periodic_lift _ _,period_pos w.fpos,period_pos w.gpos,
    off_diagonal v a b w.apart,period_pair v a b⟩

theorem Physical.patches (w : Physical f g) :
    ∃ a b : Vec, ∃ s t ρ : ℝ, patchValue f a s ρ ∧ patchValue g b t ρ := by
  obtain ⟨a,x⟩ := w.f₀
  obtain ⟨b,y⟩ := w.g₀
  obtain ⟨s,L,e⟩ := positive_patch w.left.continuous x
  obtain ⟨t,R,j⟩ := positive_patch w.right.continuous y
  have p := lt_min e.2.1 j.2.1
  exact ⟨a,b,s,t,min L R,e.shrink p (min_le_left _ _),j.shrink p (min_le_right _ _)⟩

#print axioms XuGap.MagneticGrid.Regularity.Physical
#print axioms XuGap.MagneticGrid.Regularity.Charts
#print axioms XuGap.MagneticGrid.Regularity.Physical.charts
#print axioms XuGap.MagneticGrid.Regularity.Physical.patches

end XuGap.MagneticGrid.Regularity
