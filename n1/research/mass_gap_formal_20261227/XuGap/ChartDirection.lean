import XuGap.VectorSymbol
import XuGap.ChartPair
import XuGap.HookCartesian

/-!
# Physical displacement of a multiplet component

The inverse Pauli transform is applied before contracting with the
real displacement. The identity includes time and arbitrary spatial
directions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

def PointMultiplet.vector (F : PointMultiplet Z.fields.susy V τ)
    (v : Momentum) (u : V) :=
  ∑ j, (v j : ℂ) • pauliRead j (fun x => F.deriv x.1 x.2 u)

theorem pauliRead_entry {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (P : Fin 4 → Y) (j : Fin 4) :
    pauliRead j (fun x => pauliEntry P x.1 x.2) = P j := by
  fin_cases j <;>
    simp [pauliRead,pauliEntry,smul_add,smul_sub,smul_smul,neg_mul,
      div_mul_eq_mul_div,Complex.I_mul_I] <;> module

theorem MultipletChart.cartesian_deriv {d : ℝ} (hd : 0 ≤ d) (u : V) (j : Fin 4) :
    C.full (pauliRead j (fun x => F.deriv x.1 x.2 u)) d =
      translationSlot (C.full u d) (J.axisMoment j d) := by
  let L : V →ₗ[ℂ] H →L[ℂ] H := (LinearMap.proj d).comp C.full
  have h (i k : Fin 2) : L (F.deriv i k u) = translationSlot (C.full u d) (J.pauli d i k) :=
    C.full_deriv hd i k u
  change L _ = _
  rw [pauliRead_map]
  simp only [h,JointSpectrum.pauli,← pauliRead_map,pauliRead_entry]

theorem MultipletChart.vector_action {d : ℝ} (hd : 0 ≤ d) (v : Momentum) (u : V) :
    C.full (F.vector v u) d =
      translationAction (J.vectorMoment v d) (C.full u d) := by
  change _ = translationSlot (C.full u d) (J.vectorMoment v d)
  simp only [PointMultiplet.vector,JointSpectrum.vectorMoment,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,C.cartesian_deriv hd]

theorem MultipletChart.point_axis {d : ℝ} (hd : 0 ≤ d) (v : Momentum) (u : V) (t : ℝ) :
    HasDerivAt (fun a : ℝ => J.transport (a • v) (C.full u d))
      (J.transport (t • v) (C.full (F.vector v u) d)) t := by
  have h := J.vector_start (C.in_band u d) v
  rw [← C.vector_action hd] at h
  have hr := ((J.transport (t • v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hp := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hr :
    HasDerivAt (fun a : ℝ => J.transport (t • v) (J.transport (a • v) (C.full u d)))
      (J.transport (t • v) (C.full (F.vector v u) d)) (t-t))
  refine hp.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  change J.transport (a • v) _ = J.transport _ (J.transport ((a-t) • v) _)
  rw [← J.transport_add,← add_smul,show t+(a-t) = a by ring]

#print axioms XuGap.pauliRead_entry
#print axioms XuGap.MultipletChart.cartesian_deriv
#print axioms XuGap.MultipletChart.vector_action
#print axioms XuGap.MultipletChart.point_axis

end XuGap
