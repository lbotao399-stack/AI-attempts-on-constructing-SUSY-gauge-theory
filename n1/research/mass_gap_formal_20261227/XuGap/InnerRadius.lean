import XuGap.InnerApprox

/-!
# A single localization region suffices along a finite spatial segment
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
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}

def FieldApprox.enlarge (d : FieldApprox X e r p D) (h : r ≤ R) :
    FieldApprox X e R p D where
  A := d.A
  k := d.k
  K := d.K
  growth := d.growth
  limit := d.limit
  radius n := by
    have k : columnBall e r 0 ⊆ columnBall e R 0 :=
      Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr e.property.1.le))
    exact ⟨(d.radius n).1.enlarge k,(d.radius n).2.enlarge k⟩

theorem InnerApprox.enlarge (a : InnerApprox X r u D) (h : r ≤ R) :
    InnerApprox X R u D :=
  ⟨⟨(Classical.choice a.1).enlarge h⟩,⟨(Classical.choice a.2).enlarge h⟩⟩

theorem InnerApprox.scale (a : InnerApprox X r u D) (z : ℂ) :
    InnerApprox X r u (z • D) := by
  have k (Q : ℝ → H →L[ℂ] H) : variationSlice Q (z • D) = z • variationSlice Q D := by
    funext c
    simp only [variationSlice,Pi.smul_apply,map_smul]
  rw [InnerApprox,k,k]
  exact ⟨⟨(Classical.choice a.1).scale z⟩,⟨(Classical.choice a.2).scale z⟩⟩

def FieldApprox.congr (d : FieldApprox X e r p D) (h : ∀ c, 0 < c → D c = Y c) :
    FieldApprox X e r p Y where
  A := d.A
  radius := d.radius
  k := d.k
  K := d.K
  growth := d.growth
  limit j := by rw [← h _ (by positivity)]; exact d.limit j

theorem InnerApprox.congr (a : InnerApprox X r u D) (h : ∀ c, 0 < c → D c = Y c) :
    InnerApprox X r u Y := by
  refine ⟨⟨(Classical.choice a.1).congr ?_⟩,⟨(Classical.choice a.2).congr ?_⟩⟩ <;>
    intro c hc <;> simp only [variationSlice,h c hc]

#print axioms XuGap.InnerApprox.enlarge
#print axioms XuGap.InnerApprox.scale
#print axioms XuGap.InnerApprox.congr

end XuGap
