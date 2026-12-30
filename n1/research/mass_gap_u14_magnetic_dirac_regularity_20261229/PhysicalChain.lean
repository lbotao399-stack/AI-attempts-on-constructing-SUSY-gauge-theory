import Regularity.PhysicalOrder
import Regularity.PhysicalBumps

/-!
# The same fixed mass-normalized ratio along every auxiliary chain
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

open XuGap.MagneticMixedDerivatives947 (MagCoord)

def physicalRatio (u : Micro S) (z : Chain u.side S.n) (f g : Vec → ℝ) :=
  let F := rawMass u (periodize S.period f)
  let G := rawMass u (periodize S.period g)
  (∫ A, heldDensity u z F G A ∂linkMeasure S.n) /
    ((u.vac.compensated:ℂ)*(physicalMass f g:ℂ))

theorem chain_eq (e : Even u.side) (z : Chain u.side S.n) (f g : Vec → ℝ) :
    physicalRatio u z f g =
      normalizedMass u (periodize S.period f) (periodize S.period g) / (physicalMass f g:ℂ) := by
  rw [normalized_transport u e _ _ z,div_div]
  rfl

theorem chain_floor (e : Even u.side) (z : Chain u.side S.n) (w : Physical f g)
    (v : inserted u f g P) :
    0 < P / physicalMass f g ∧ P / physicalMass f g ≤ (physicalRatio u z f g).re ∧
      (physicalRatio u z f g).im = 0 := by
  obtain ⟨_,_,⟨_,_,_,_,h,k,y⟩,_⟩ := v
  rw [chain_eq e z,show normalizedMass u (periodize S.period f) (periodize S.period g) =
    ((normalizedMass u (periodize S.period f) (periodize S.period g)).re:ℂ) from
      Complex.ext rfl y,←Complex.ofReal_div,
      Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨div_pos h w.mass_pos,div_le_div_of_nonneg_right k w.mass_pos.le,rfl⟩

theorem chain_positive (e : Even u.side) (w : Physical f g)
    (r : inserted u f g P) (z : Chain u.side S.n) :
    0 < (physicalRatio u z f g).re ∧ (physicalRatio u z f g).im = 0 := by
  obtain ⟨a,b,c⟩ := chain_floor e z w r
  exact ⟨a.trans_le b,c⟩

#print axioms XuGap.MagneticGrid.Regularity.physicalRatio
#print axioms XuGap.MagneticGrid.Regularity.chain_eq
#print axioms XuGap.MagneticGrid.Regularity.chain_floor
#print axioms XuGap.MagneticGrid.Regularity.chain_positive

end XuGap.MagneticGrid.Regularity
