import XuGap.ChartDirection

/-!
# Definite parity on the point multiplet
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {p : Bool} {u v : V}

def SingleParity (F : PointMultiplet G V τ) (p : Bool) (u : V) :=
  ∀ t, F.smear t (!p) u = 0

variable (h : SingleParity F p u)

include h in
theorem SingleParity.scale (z : ℂ) : SingleParity F p (z • u) := by
  intro t
  rw [map_smul,h,smul_zero]

include h in
theorem SingleParity.add (k : SingleParity F p v) : SingleParity F p (u+v) := by
  intro t
  rw [map_add,h,k,zero_add]

include h in
theorem SingleParity.Q (i : Fin 2) : SingleParity F (!p) (F.Q i u) := by
  intro t
  rw [F.hQ,Bool.not_not,h,map_zero]

include h in
theorem SingleParity.bar (i : Fin 2) : SingleParity F (!p) (F.bar i u) := by
  intro t
  rw [F.hbar,Bool.not_not,h,map_zero]

include h in
theorem SingleParity.deriv (i j : Fin 2) : SingleParity F p (F.deriv i j u) := by
  intro t
  rw [F.hd,h,map_zero]

theorem PointMultiplet.current_parity (F : PointMultiplet G V τ) (i j : Fin 2) :
    SingleParity F false (F.J i j) := by
  intro t
  rw [F.hJ]
  rfl

theorem PointMultiplet.anomaly_parity (F : PointMultiplet G V τ) :
    SingleParity F false F.X := by
  intro t
  rw [F.hX]
  rfl

variable [CompleteSpace H] {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {J : JointSpectrum H} {Z : ContinuumSector J Λ ι}
    {B : PointMultiplet Z.fields.susy V τ}

theorem SingleParity.vector (k : SingleParity B p u) (w : Momentum) :
    SingleParity B p (B.vector w u) := by
  intro t
  have ht (i j) : B.smear t (!p) (B.deriv i j u) = 0 := k.deriv i j t
  simp only [PointMultiplet.vector,map_sum,map_smul,pauliRead_map,ht,pauliRead_zero,
    smul_zero,Finset.sum_const_zero]

theorem MultipletChart.single (C : MultipletChart Z B) (k : SingleParity B p u) (c : ℝ) :
    C.full u c = C.part p c u := by
  have a := C.absent k c
  rw [C.split]
  cases p
  · exact add_eq_left.mpr a
  · exact add_eq_right.mpr a

def MultipletChart.approx (C : MultipletChart Z B) (k : SingleParity B p u)
    (e : GapScale) {r : ℝ} (hr : 0 < r) :
    FieldApprox Z e r (Z.fields.parity (C.label p u)) (C.scaledPoint e u) :=
  have he : C.scaledPoint e u = Z.pointSlice (C.label p u) e := funext fun _ => C.single k _
  he.symm ▸ Z.pointApprox (C.label p u) e hr

#print axioms XuGap.SingleParity.scale
#print axioms XuGap.SingleParity.add
#print axioms XuGap.SingleParity.Q
#print axioms XuGap.SingleParity.bar
#print axioms XuGap.SingleParity.deriv
#print axioms XuGap.PointMultiplet.current_parity
#print axioms XuGap.PointMultiplet.anomaly_parity
#print axioms XuGap.SingleParity.vector
#print axioms XuGap.MultipletChart.single

end XuGap
