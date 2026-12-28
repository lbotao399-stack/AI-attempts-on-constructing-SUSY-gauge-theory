import XuGap.ColumnLaw

/-!
# Finite recovery without a bound on the spin of all point fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)

include D in
theorem TensorLaw.column (n : ℕ) (i : Fin (n+1)) (v : V) :
    isDottedColumn P B₀.rightSquare n (B₀.column n i v) := by
  have hv : v ∈ Submodule.span ℂ (range B₀.basis) := by rw [B₀.basis.span_eq]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨j,rfl⟩ := hv; exact D.column_basis n i j
  | zero => simp [isDottedColumn,PureDotted]
  | add x y _ _ hx hy =>
    refine ⟨?_,?_,?_⟩
    · intro g d
      simp only [map_add,LinearMap.add_apply,hx.1 g,hy.1 g]
    · intro w
      simp only [map_add,LinearMap.add_apply,hx.2.1,hy.2.1,neg_add]
    intro w
    simp only [map_add,LinearMap.add_apply,hx.2.2,hy.2.2,smul_add]
  | smul c x _ hx =>
    refine ⟨?_,?_,?_⟩
    · intro g d
      simp only [map_smul,LinearMap.smul_apply,hx.1 g]
    · intro w
      simp only [map_smul,LinearMap.smul_apply,hx.2.1,smul_neg]
    intro w
    simp only [map_smul,LinearMap.smul_apply,hx.2.2,smul_comm c]

variable (B₀) in
def TensorBasis.recover (k : ℕ) : Module.End ℂ V :=
  ∑ n ∈ Finset.range k, ∑ i, (B₀.column n i).flip (dottedBasis n i)

theorem TensorBasis.recover_read (B₀ : TensorBasis V) (k : ℕ) (v : V) :
    B₀.recover k v = ∑ n ∈ Finset.range k, ∑ i, B₀.column n i v (dottedBasis n i) := by
  simp only [recover,LinearMap.sum_apply,LinearMap.flip_apply]

theorem TensorBasis.recover_basis (B₀ : TensorBasis V) (i : B₀.L.indices)
    (a : B₀.L.undotted i.1 = 0) (b : B₀.L.odd i.1 = true)
    (k : ℕ) (h : B₀.L.dotted i.1 < k) :
    B₀.recover k (B₀.basis i) = B₀.basis i := by
  rw [B₀.recover_read]
  simp only [B₀.column_basis,b]
  rw [slotColumn_recover _ _ a _ h,B₀.inject_unit]

#print axioms XuGap.TensorLaw.column
#print axioms XuGap.TensorBasis.recover_read
#print axioms XuGap.TensorBasis.recover_basis

end XuGap
