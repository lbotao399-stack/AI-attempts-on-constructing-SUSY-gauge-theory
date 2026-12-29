import XuGap.NativeOriginalB7WilsonRegroupIdentity947

/-! Read the common finite list on the actual scalar pair. The angular table can have additional channels, repeated terms or another radial basis. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {n : ℕ}
    (a : Fin n → ℝ → ℂ) (w : Fin n → W) (send : W →ₗ[ℂ] V)
    (O : WilsonTable A V) (s : V)

structure ConstantColumns where
  split : Fin n → Fin O.n → ℂ
  radial : ∀ j t, a j t = ∑ i, O.c i t * split j i
  value : ∀ i, O.op i (1,0) s s = ∑ j, split j i • send (w j)

variable {a w send O s} (D : ConstantColumns a w send O s)

include D in
theorem ConstantColumns.apply (t : ℝ) :
    O.value s s (1,0) t = send (∑ j, a j t • w j) := by
  simp only [WilsonTable.value,D.value,D.radial,Finset.smul_sum,smul_smul,
    map_sum,map_smul,Finset.sum_smul]
  exact Finset.sum_comm

include D in
theorem ConstantColumns.part {I : Type} (sep : Separated I V) (c : FinitePart)
    (x : W) (hx : ∀ l : W →ₗ[ℂ] ℂ,
      c.value (fun t => l (∑ j, a j t • w j)) = l x) :
    O.collision c s = send x := by
  apply sep.detects
  intro i
  rw [nativeWilsonCollision_read]
  simp_rw [D.apply]
  exact hx ((sep.eval i).comp send)

def sendWithUnit (one : V) (T : W →ₗ[ℂ] V) : ℂ × W →ₗ[ℂ] V :=
  (LinearMap.id.smulRight one).coprod T

theorem sendWithUnit_apply (one : V) (T : W →ₗ[ℂ] V) (z : ℂ) (x : W) :
    sendWithUnit one T (z,x) = z • one + T x := rfl

#print axioms XuGap.NativeSchwartz.ConstantColumns
#print axioms XuGap.NativeSchwartz.ConstantColumns.apply
#print axioms XuGap.NativeSchwartz.ConstantColumns.part
#print axioms XuGap.NativeSchwartz.sendWithUnit
#print axioms XuGap.NativeSchwartz.sendWithUnit_apply
end XuGap.NativeSchwartz
