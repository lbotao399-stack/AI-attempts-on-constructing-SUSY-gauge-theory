import D4Bridge.RowComparisons

/-! Probing the transformed sum at each spectator on its own tail recovers all separate rows. The proof uses independence of the given radial germs. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

theorem comparisons_of_rows (cov : EuclideanRows P A T) (P₀ : Separated I V)
    (p : TurnProbe P B₀ m I) :
    ∀ᶠ t in atTop, rowComparison P A P₀ p (totalRow T t) = 0 := by
  obtain ⟨⟨g,hg⟩,ω,i,k,a⟩ := p
  have h : T.respects g.1 g.2 (A.compress g.2) := by
    rcases hg with rfl | ⟨u,r,h,p,t,rfl⟩ | ⟨t,rfl⟩
    · exact cov.parity
    · exact cov.plane r h p t
    exact cov.circle t
  filter_upwards [h ω i k] with t ht
  rw [row_difference]
  exact sub_eq_zero.mpr (congrArg (P₀.eval a) ht)

theorem comparison_row (p : TurnProbe P B₀ m I)
    (h : ∀ᶠ t in atTop, rowComparison P A P₀ p (totalRow T t) = 0) :
    ∀ j, rowComparison P A P₀ p (T.coeff j) = 0 := by
  apply T.independent (fun j => rowComparison P A P₀ p (T.coeff j))
  simpa only [totalRow,map_sum,map_smul,smul_eq_mul] using h

theorem rows_of_comparisons
    (h : ∀ j, ∀ p : TurnProbe P B₀ m I, rowComparison P A P₀ p (T.coeff j) = 0) :
    EuclideanRows P A T := by
  have all (g : {g // allowedTurn P B₀ g}) :
      T.respects g.1.1 g.1.2 (A.compress g.1.2) := by
    intro ω i k
    apply Eventually.of_forall
    intro t
    apply P₀.detects
    intro a
    apply sub_eq_zero.mp
    rw [← row_difference]
    simp only [totalRow,map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]
  refine ⟨all ⟨_,Or.inl rfl⟩,?_,?_⟩
  · intro u r g t z
    exact all ⟨_,Or.inr (Or.inl ⟨u,r,g,t,z,rfl⟩)⟩
  exact fun t => all ⟨_,Or.inr (Or.inr ⟨t,rfl⟩)⟩

#print axioms XuGap.NativeSchwartz.comparisons_of_rows
#print axioms XuGap.NativeSchwartz.comparison_row
#print axioms XuGap.NativeSchwartz.rows_of_comparisons
end XuGap.NativeSchwartz
