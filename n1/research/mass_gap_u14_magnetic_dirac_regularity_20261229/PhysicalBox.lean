import Regularity.CapClock

/-!
# Fixed physical coordinates and a cap inside the central cell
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

def originCell : Vec := fun _ => 1/2

def embedPoint (d : ℝ) (x : Vec) : Vec := originCell + d⁻¹ • x

def physicalPoint (d : ℝ) (y : Vec) : Vec := d • (y - originCell)

def physicalTest (d : ℝ) (f : Vec → ℝ) := f ∘ physicalPoint d

theorem physical_cont (d : ℝ) (u : Continuous f) : Continuous (physicalTest d f) :=
  u.comp (continuous_const.smul (continuous_id.sub continuous_const))

theorem recover_physical (h : 0 < d) (x : Vec) :
    physicalPoint d (embedPoint d x) = x := by
  rw [physicalPoint,embedPoint,add_sub_cancel_left,smul_inv_smul₀ h.ne']

theorem recover_cell (h : 0 < d) (y : Vec) :
    embedPoint d (physicalPoint d y) = y := by
  rw [physicalPoint,embedPoint,inv_smul_smul₀ h.ne',add_sub_cancel]

def central (y : Vec) : Prop := ∀ i, 1/4 < y i ∧ y i < 3/4

theorem central.cell (h : central a) : a ∈ unitCell := by
  intro i _
  have q := h i
  exact ⟨by linarith,by linarith⟩

theorem central.closed (h : central a) : a ∈ box := by
  constructor
  · intro i
    change 0 ≤ a i
    linarith [(h i).1]
  · intro i
    change a i ≤ 1
    linarith [(h i).2]

theorem central_embedding (q : 4*‖a‖ < d) : central (embedPoint d a) := by
  have w : 0 < d := by linarith [norm_nonneg a]
  intro i
  have t : |a i| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
  have u : |a i/d| < 1/4 := by
    rw [abs_div,abs_of_pos w,div_lt_iff₀ w]
    linarith
  rw [abs_lt] at u
  change 1/4 < 1/2 + d⁻¹ * a i ∧ 1/2 + d⁻¹ * a i < 3/4
  rw [←div_eq_inv_mul]
  constructor <;> linarith

theorem no_crossing (z : ℤ) (l : -1 < (z:ℝ)) (r : (z:ℝ) < 1) : z = 0 := by
  have a : (-1:ℤ) < z := by exact_mod_cast l
  have b : z < 1 := by exact_mod_cast r
  omega

theorem central_cap (p : 0 < δ) (m : δ < 1/4) (h : central a)
    (t : b ∈ box) (g : cap a δ b ≠ 0) : dist b a ≤ δ := by
  obtain ⟨z,w⟩ := cap_support p (by linarith) (subset_tsupport _ g)
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg p.le]
  intro i
  have t' : 0 ≤ b i := t.1 i
  have s' : b i ≤ 1 := t.2 i
  have y := h i
  have u := abs_le.mp (w i)
  have e := no_crossing (z i) (by linarith) (by linarith)
  simpa [Pi.sub_apply,Real.norm_eq_abs,e] using w i

#print axioms XuGap.MagneticGrid.Regularity.originCell
#print axioms XuGap.MagneticGrid.Regularity.embedPoint
#print axioms XuGap.MagneticGrid.Regularity.physicalPoint
#print axioms XuGap.MagneticGrid.Regularity.physicalTest
#print axioms XuGap.MagneticGrid.Regularity.physical_cont
#print axioms XuGap.MagneticGrid.Regularity.recover_physical
#print axioms XuGap.MagneticGrid.Regularity.recover_cell
#print axioms XuGap.MagneticGrid.Regularity.central
#print axioms XuGap.MagneticGrid.Regularity.central.cell
#print axioms XuGap.MagneticGrid.Regularity.central.closed
#print axioms XuGap.MagneticGrid.Regularity.central_embedding
#print axioms XuGap.MagneticGrid.Regularity.no_crossing
#print axioms XuGap.MagneticGrid.Regularity.central_cap

end XuGap.MagneticGrid.Regularity
