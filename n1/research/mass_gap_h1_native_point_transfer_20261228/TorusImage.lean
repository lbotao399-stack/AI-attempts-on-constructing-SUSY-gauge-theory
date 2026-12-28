import D4Bridge.TorusEntries
import D4Bridge.TorusWeights
import D4Bridge.LineCharacter

/-! A single eigenvector measurement at one fixed diagonal element determines its law for every lift of every complex diagonal. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (poly : diagonalOrbits C B)

theorem columns_ext {M N : Module.End ℂ WeylPair}
    (h : ∀ i, M (spinUnit i) = N (spinUnit i)) : M = N := by
  apply LinearMap.ext
  intro x
  have e : x = x 0 • spinUnit 0 + x 1 • spinUnit 1 := by
    ext i
    fin_cases i <;> simp [spinUnit,Pi.single_apply]
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  simp only [map_add,map_smul,h]

theorem torus_pow (z : ℂ) (n : ℕ) :
    torusSpin z ^ n = torusSpin (z ^ n) := by
  apply columns_ext
  intro i
  induction n with
  | zero => simp [torus_spin]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply,ih,torus_spin,map_smul,torus_spin,smul_smul,torus_spin]
    fin_cases i <;> simp [torusSign,pow_succ,mul_comm]

include par det cover poly in
theorem torus_image {g : Λ} (e : B.matrix g = torusSpin spinFrequency)
    {v : V} {a b : ℤ}
    (q : pointAction par det cover g v = torusWeight a b spinFrequency • v)
    {r : Λ} {z : ℂ} (hz : z ≠ 0) (hr : B.matrix r = torusSpin z) :
    pointAction par det cover r v = torusWeight a b z • v := by
  have orbit (n : ℕ) :
      pointAction par det cover (g^n) v = torusWeight a b spinFrequency ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,ih,map_smul,q,smul_smul,pow_succ]
  obtain ⟨m,w,u,h⟩ := point_expansion par det cover poly v
  choose p j c hw using fun k => torus_monomial (w k)
  have read' (l : Λ) (t : ℂ) (ht : t ≠ 0) (d : B.matrix l = torusSpin t) :
      pointAction par det cover l v = ∑ k, torusWeight (p k) (j k) t • c k • u k := by
    rw [h,d]
    exact Finset.sum_congr rfl fun k _ => by rw [hw k t ht,smul_smul]
  rw [read' r z hz hr]
  apply recover_torus
  intro n
  rw [← orbit,read' (g^n) _ (pow_ne_zero n frequency_ne) (by rw [map_pow,e,torus_pow])]

#print axioms XuGap.NativeSchwartz.columns_ext
#print axioms XuGap.NativeSchwartz.torus_pow
#print axioms XuGap.NativeSchwartz.torus_image
end XuGap.NativeSchwartz
