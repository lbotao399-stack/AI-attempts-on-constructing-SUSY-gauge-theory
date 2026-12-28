import D4Bridge.ShearRestriction

/-! Restrict matrix polynomials to the entire upper unipotent family including the kernel. -/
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

theorem upper_entry_value (i j : Fin 2) :
    (∀ z, upperSpin z (spinUnit i) j = z) ∨
    (∀ z, upperSpin z (spinUnit i) j = upperSpin 0 (spinUnit i) j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,upper_first,upper_second] <;>
    simp [spinUnit,Pi.single_apply]

theorem upper_entry_powers (x : SpinEntry) :
    ∃ (a b : ℕ) (c : ℂ), ∀ z,
      spinEntry (upperSpin z) x = z^a * (conj z)^b * c := by
  obtain ⟨d,i,j⟩ := x
  have u : conj (spinUnit i) = spinUnit i := by
    ext j
    simp [spinUnit,Pi.single_apply]
  rcases upper_entry_value i j with e | e
  · cases d
    · exact ⟨1,0,1,fun z => by simp [spinEntry,e]⟩
    · exact ⟨0,1,1,fun z => by simp [spinEntry,dottedMap,u,e]⟩
  · cases d
    · exact ⟨0,0,upperSpin 0 (spinUnit i) j,fun z => by simp [spinEntry,e z]⟩
    · exact ⟨0,0,conj (upperSpin 0 (spinUnit i) j),fun z => by
        simp [spinEntry,dottedMap,u,e z]⟩

theorem upper_monomial_powers (x : List SpinEntry) :
    ∃ (a b : ℕ) (c : ℂ), ∀ z,
      spinMonomial (upperSpin z) x = z^a * (conj z)^b * c := by
  induction x with
  | nil => exact ⟨0,0,1,fun z => by simp [spinMonomial]⟩
  | cons i w ih =>
    obtain ⟨a,b,c,h⟩ := upper_entry_powers i
    obtain ⟨p,q,r,k⟩ := ih
    refine ⟨a+p,b+q,c*r,fun z => ?_⟩
    change spinEntry _ i * spinMonomial _ w = _
    rw [h,k,pow_add,pow_add]
    ring

include par det cover in
theorem shear_iff_diagonal : shearPolynomial B (pointAction par det cover) ↔
    diagonalOrbits C B := by
  refine ⟨diagonal_of_shear par det cover,fun h v => ?_⟩
  obtain ⟨n,w,u,e⟩ := point_expansion par det cover h v
  choose a b c k using fun i => upper_monomial_powers (w i)
  refine ⟨n,a,b,fun i => c i • u i,fun g z eq => ?_⟩
  rw [e,eq]
  exact Finset.sum_congr rfl fun i _ => by rw [k,mul_smul]

#print axioms XuGap.NativeSchwartz.upper_entry_value
#print axioms XuGap.NativeSchwartz.upper_entry_powers
#print axioms XuGap.NativeSchwartz.upper_monomial_powers
#print axioms XuGap.NativeSchwartz.shear_iff_diagonal
end XuGap.NativeSchwartz
