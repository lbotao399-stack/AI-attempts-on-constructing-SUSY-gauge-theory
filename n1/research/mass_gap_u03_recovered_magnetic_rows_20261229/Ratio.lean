import Recovered.Oscillation

/-! Both physical series can be truncated at different field-dependent orders. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
variable {Z : Motion d S.n a} {w : Config S.n → ℝ} {C : ℝ}
def factor (S : MagneticScales) (d : Caps) (Q : ℝ) :=
  firstAmount S / (Real.exp Q * lastAmount d)

theorem factor_pos (S : MagneticScales) (d : Caps) (Q : ℝ) : 0 < factor S d Q :=
  div_pos (first_pos _) (mul_pos (Real.exp_pos _) (last_pos _))

theorem factor_bound {u v x y Q : ℝ} (a : v ≤ u + Q) (b : firstAmount S ≤ x)
    (z : y ≤ lastAmount d) :
    factor S d Q * (Real.exp v*y) ≤ Real.exp u*x := by
  have i : Real.exp v ≤ Real.exp u * Real.exp Q := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr a
  have j := (mul_le_mul_of_nonneg_left z (Real.exp_pos v).le).trans
    (mul_le_mul_of_nonneg_right i (last_pos _).le)
  refine (mul_le_mul_of_nonneg_left j (factor_pos _ _ _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)
  rw [mul_assoc (Real.exp u),mul_left_comm]
  unfold factor
  rw [div_mul_cancel₀ _ (mul_pos (Real.exp_pos _) (last_pos _)).ne']

def readings (t : Scale p S d a r J D e W) (Z : Motion d S.n a) (k : ℕ) (β C : ℝ)
    (w : Config S.n → ℝ) (U : Config S.n) (y z : ℝ) : Prop :=
  ∃ q : U ∈ region p S, ∃ M : Mark t (Z.table U) k q,
    ∃ E : Plain t (Z.table (flatMove p S U)) k (flat_move q), ∃ i j : ℕ,
      w (flatMove p S U) ≤ w U + C ∧
      y = Real.exp (logField (S:=S) Z β w U) * M.amount i ∧
      z = Real.exp (logField (S:=S) Z β w (flatMove p S U)) * E.amount j

theorem comparison_price (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (pβ : 0 ≤ β) (U : Config S.n) (y z : ℝ) (h : readings s.scale Z k β C w U y z) :
    factor S d (toll p S d β C) * z ≤ y := by
  obtain ⟨q,M,E,i,j,t,rfl,rfl⟩ := h
  exact factor_bound (toll_bound s Z pβ q (flat_move q) t)
    (absolute_pair M i) (absolute_empty E j).2

#print axioms XuGap.MagneticGrid.Recovered.factor
#print axioms XuGap.MagneticGrid.Recovered.factor_pos
#print axioms XuGap.MagneticGrid.Recovered.factor_bound
#print axioms XuGap.MagneticGrid.Recovered.readings
#print axioms XuGap.MagneticGrid.Recovered.comparison_price

end XuGap.MagneticGrid.Recovered
end
