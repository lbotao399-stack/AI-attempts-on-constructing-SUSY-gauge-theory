import XuGap.SpinPointField
import XuGap.Initial

/-!
# Dotted spins above the fundamental representation at the unit endpoint

Use only the components of the chosen projected odd left scalar.
A statement about the Casimir eigenvalue alone would not specify
the grading or the left spin.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {D : Type} [AddCommGroup D] [Module ℂ D]
    {P : DottedSpin D WeylPair} {q : Module.End ℂ D} {z : WeylPair}
    (g : DottedFrame P z q) (v : D)
    (r : D →ₗ[ℂ] ℝ → H →L[ℂ] H)

/-- Spin k + 3/2 has 2k + 4 components. In the conjugate frame the
nontrivial representation occurs on the other factor. -/
def DottedFrame.pointFields (X : ContinuumSector S L ι) : Prop :=
  ∀ k : ℕ, ∃ (m n : ℕ) (a : SpinPointField X m n) (x : SpinSlots (m+1) (n+1)),
    ((m = 0 ∧ n = 2*k+3) ∨ (m = 2*k+3 ∧ n = 0)) ∧
    r (g.act (P.component k v)) = a.read x

theorem DottedFrame.high_span (h : g.pointFields v r X) :
    r (g.higher v) ∈ X.highSpan := by
  obtain ⟨t,ht⟩ := P.finite v
  rw [DottedFrame.higher,DottedFrame.Y,ht,map_add,g.column,add_sub_cancel_left,
    map_sum,map_sum]
  apply Submodule.sum_mem
  intro k _
  obtain ⟨m,n,a,x,b,e⟩ := h k
  rw [e]
  exact a.high (by omega) x

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]
    (hc : ∀ p, Continuous fun g => X.action.momentum g p)

include hc in
theorem DottedFrame.high_family (h : g.pointFields v r X) :
    Nonempty (HighPoints S (X.fields.vacuum : H) (r (g.higher v))) :=
  X.high_points hc (g.high_span v r h)

#print axioms XuGap.DottedFrame.high_span
#print axioms XuGap.DottedFrame.high_family

end XuGap
