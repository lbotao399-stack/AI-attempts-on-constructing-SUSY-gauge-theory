import XuGap.OriginalShortProjectedScalar851
import Mathlib.Tactic.FieldSimp
namespace XuGap.NativeSchwartz
noncomputable section
variable {A B:Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
 (X:A→ₗ[ℂ]B) (Y:B→ₗ[ℂ]A) (s:ℝ)
 (hs:0≤s) (hYX:∀ x,Y (X x)=(s:ℂ) • x)
open scoped InnerProductSpace
/-- Literal original orthogonal band block at nonzero momentum,
where Y=X†, X†X=sI, s=v·v. Same graph and normalization as Bands(3). -/
def originalShortBandTop851 : A×B→ₗ[ℂ]A:=
  (((1+s:ℝ)⁻¹:ℝ):ℂ) • ((LinearMap.fst ℂ A B)+Y.comp (LinearMap.snd ℂ A B))
def originalShortBandProjection851 : A×B→ₗ[ℂ]A×B:=
  (originalShortBandTop851 Y s).prod (X.comp (originalShortBandTop851 Y s))
include hs hYX in
/-- Actual Bands graph projection fixes the original occupied graph. -/
theorem originalShortBandFix851 (z:A×B):
    originalShortBandProjection851 X Y s (originalShortGraphRead851 X z)=originalShortGraphRead851 X z:=by
  have hnon:((1+s:ℝ):ℂ)≠0:=by exact_mod_cast (show 1+s≠0 by linarith)
  have he:originalShortBandTop851 Y s (originalShortGraphRead851 X z)=z.1:=by
    change (((1+s:ℝ)⁻¹:ℝ):ℂ) • (z.1+Y (X z.1))=z.1
    have he':z.1+(s:ℂ) • z.1=(1+(s:ℂ)) • z.1:=by rw [add_smul,one_smul]
    rw [hYX,he',smul_smul]
    push_cast
    -- normalize the reciprocal of the actual positive scalar
    have hh:((1+((s:ℝ):ℂ))⁻¹)*(1+(s:ℂ))=1:=inv_mul_cancel₀ (by simpa using hnon)
    rw [hh,one_smul]
  apply Prod.ext
  · exact he
  · exact congrArg X he
/-- Every output is in the same actual graph, by the literal block
formula (not merely the same dimension). -/
theorem originalShortBandRange851 (z:A×B):
    (originalShortBandProjection851 X Y s z).2=X (originalShortBandProjection851 X Y s z).1:=rfl
include hs hYX in
theorem originalShortBandIdem851 (z:A×B):
    originalShortBandProjection851 X Y s (originalShortBandProjection851 X Y s z)=originalShortBandProjection851 X Y s z:=by
  have he:originalShortGraphRead851 X (originalShortBandProjection851 X Y s z)=originalShortBandProjection851 X Y s z:=by
    apply Prod.ext <;> rfl
  calc
    _=originalShortBandProjection851 X Y s (originalShortGraphRead851 X (originalShortBandProjection851 X Y s z)):=by rw [he]
    _=originalShortGraphRead851 X (originalShortBandProjection851 X Y s z):=originalShortBandFix851 X Y s hs hYX _
    _=_:=he
#print axioms originalShortBandFix851
#print axioms originalShortBandRange851
#print axioms originalShortBandIdem851
end
end XuGap.NativeSchwartz
