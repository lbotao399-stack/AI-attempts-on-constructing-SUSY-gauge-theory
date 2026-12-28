import XuGap.TurnPair
import XuGap.UniformSlice

/-!
# Two stages of local approximation at a fixed separation

The approximating fields in the outer limit have one polynomial
bound. The inner approximation by core polynomials is allowed its
own constants and degree for each separate field.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}

def SliceApprox (X : ContinuumSector S L ι) (e : GapScale) (r : ℝ) (p : Bool)
    (D : ℝ → H →L[ℂ] H) : Prop :=
  ∃ (U : ℕ → ℝ → H →L[ℂ] H) (m : ℕ) (C : ℝ), MatrixLimit U D atTop ∧
    ∀ n, SliceGrowth (U n) m C ∧ Nonempty (FieldApprox X e r p (U n))

omit [CompleteSpace H] in
theorem MatrixLimit.growth {U : ℕ → ℝ → H →L[ℂ] H}
    (h : MatrixLimit U D atTop) (hg : ∀ n, SliceGrowth (U n) m C) :
    SliceGrowth D m C := by
  refine ⟨(hg 0).nonneg,fun j => le_of_tendsto (h j).norm ?_⟩
  exact Eventually.of_forall (fun n => (hg n).poly j)

theorem FieldApprox.outer (a : FieldApprox X e r p D) : SliceApprox X e r p D :=
  ⟨fun _ => D,a.k,a.K,fun _ => tendsto_const_nhds,fun _ => ⟨a.poly,⟨a⟩⟩⟩

theorem SliceApprox.growth (h : SliceApprox X e r p D) :
    ∃ m C, SliceGrowth D m C := by
  obtain ⟨U,k,K,ha,hb⟩ := h
  exact ⟨k,K,ha.growth (fun n => (hb n).1)⟩

theorem SliceApprox.congr (h : SliceApprox X e r p D)
    (k : ∀ b : ℝ, 0 < b → D b = Y b) : SliceApprox X e r p Y := by
  obtain ⟨U,m,C,a,b⟩ := h
  refine ⟨U,m,C,fun j => ?_,b⟩
  rw [← k _ (by positivity : 0 < 1+(j:ℝ))]
  exact a j

#print axioms XuGap.MatrixLimit.growth
#print axioms XuGap.FieldApprox.outer
#print axioms XuGap.SliceApprox.growth
#print axioms XuGap.SliceApprox.congr

end XuGap
