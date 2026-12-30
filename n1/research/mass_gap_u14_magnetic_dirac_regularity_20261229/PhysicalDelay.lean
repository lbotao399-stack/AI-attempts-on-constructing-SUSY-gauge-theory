import Regularity.PhysicalPair

/-!
# A linear microscopic depth in the physical period index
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

theorem side_bound (Y : Boxes S) (l j : ℕ) :
    S.period * (3:ℝ)^j ≤ ((Y.fixed l j).side:ℝ) := by
  have e : (Y.fixed l j).side = S.n*3^(Y.k*Y.N j) := by
    change S.n*(3^Y.k)^(Y.N j) = _
    rw [pow_mul]
  have h : j ≤ Y.k*Y.N j := (Y.deeper.id_le j).trans (Nat.le_mul_of_pos_left _ Y.kpos)
  rw [terminal_period Y,e,Y.side]
  push_cast
  have q : (1:ℝ) ≤ 32*3^Y.i := by
    have r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=Y.i)
    linarith
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) q)
    (pow_le_pow_right₀ (by norm_num) h) (by positivity) (by positivity)

theorem depth_suffices (Y : Boxes S) (l j k N : ℕ) (a : 0 < ρ)
    (v : P < 3^k * ρ^(N+2))
    (h : k + (N+1)*periodIndex S.x Y.i ≤ j) :
    P < ((Y.fixed l j).side:ℝ)*(ρ/S.period)^(N+2) := by
  have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h
  rw [pow_add,mul_comm (N+1),pow_mul,←terminal_period Y] at q
  have p := S.period_pos
  have t : (3:ℝ)^k * ρ^(N+2) = S.period * (3^k * S.period^(N+1)) * (ρ/S.period)^(N+2) := by
    rw [div_pow,show S.period^(N+2) = S.period^(N+1)*S.period from pow_succ _ _]
    field_simp
    ring
  rw [t] at v
  exact v.trans_le (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left q p.le).trans (side_bound Y l j)) (by positivity))

def delay (N j₀ : ℕ) (Y : Boxes S) := j₀ + (N+1)*periodIndex S.x Y.i

theorem common_delay (a : 0 < ρ) (P : ℝ) (J N : ℕ) : ∃ j₀ : ℕ,
    ∀ (S : MagneticScales) (Y : Boxes S) (l j : ℕ), delay N j₀ Y ≤ j →
      J ≤ j ∧ P < ((Y.fixed l j).side:ℝ)*(ρ/S.period)^(N+2) := by
  obtain ⟨k,t⟩ := pow_unbounded_of_one_lt (P/ρ^(N+2)) (by norm_num : (1:ℝ) < 3)
  refine ⟨max k J,fun S Y l j h => ?_⟩
  unfold delay at h
  exact ⟨by omega,depth_suffices Y l j k N a ((div_lt_iff₀ (by positivity)).mp t) (by omega)⟩

#print axioms XuGap.MagneticGrid.Regularity.side_bound
#print axioms XuGap.MagneticGrid.Regularity.depth_suffices
#print axioms XuGap.MagneticGrid.Regularity.delay
#print axioms XuGap.MagneticGrid.Regularity.common_delay

end XuGap.MagneticGrid.Regularity
