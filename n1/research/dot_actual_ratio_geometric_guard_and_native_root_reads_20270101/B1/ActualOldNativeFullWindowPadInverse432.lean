import OriginalActualPhysicalWindowResidual851

/-! Literal full ALL-column NativeWindowRoster (original
blob 73b298f7c6d76f2ef6362abe887da94feffa4a95), including
inactive identity-completed columns. Identity padding only
proves the actual same own local Gram inverse columns;
does NOT alter the actual full Gram/selected marginal.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)

def actualOldNativeFullWindowDiag432(i:G):Matrix G G ℝ:=
  fun x y=>if x∈O.patch i∧x=y then 1 else 0

def actualOldNativeFullWindowPad432(i:G):Matrix G G ℝ:=
  fun x y=>if hx:x∈O.patch i then
    if hy:y∈O.patch i then A x y else 0
  else if x=y then 1 else 0

def actualOldNativeFullWindowPadInverse432(i:G):Matrix G G ℝ:=
  fun x y=>if hx:x∈O.patch i then
    if hy:y∈O.patch i then (actualLocalGram A O 0 i)⁻¹ ⟨x,hx⟩ ⟨y,hy⟩ else 0
  else if x=y then 1 else 0

theorem actualOldNativeFullWindowPadDiagEq432(i:G):
    actualOldNativeFullWindowPad432 A O i=
      actualOldNativeFullWindowDiag432 O i*A*actualOldNativeFullWindowDiag432 O i+
        1-actualOldNativeFullWindowDiag432 O i:=by
  ext x y
  unfold actualOldNativeFullWindowPad432 actualOldNativeFullWindowDiag432
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply]
  by_cases hx:x∈O.patch i <;> by_cases hy:y∈O.patch i <;>
    by_cases hxy:x=y <;> simp_all [Finset.sum_ite_eq',Finset.sum_ite_eq] <;> ring

/-- Both inside blocks equal the actual principal Gram
and its genuine inverse; outside is the unchanged unit.
The actual A positive-definite receipt supplies the
principal inverse, not a new free padded inverse. -/
theorem actualOldNativeFullWindowPadInverseRight432(hA:A.PosDef)(i:G):
    actualOldNativeFullWindowPad432 A O i*actualOldNativeFullWindowPadInverse432 A O i=1:=by
  classical
  have hs:actualLocalGram A O 0 i*(actualLocalGram A O 0 i)⁻¹=1:=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (actualLocalGramPosDef A hA O 0 (by norm_num) i).isUnit)
  ext x y
  by_cases hx:x∈O.patch i
  · by_cases hy:y∈O.patch i
    · have he:=congrArg (fun P:Matrix (O.patch i) (O.patch i) ℝ=>P ⟨x,hx⟩ ⟨y,hy⟩) hs
      rw [Matrix.mul_apply]
      rw [←Finset.sum_subset (Finset.subset_univ (O.patch i))]
      · rw [←Finset.sum_attach]
        simpa [actualOldNativeFullWindowPad432,actualOldNativeFullWindowPadInverse432,
          actualLocalGram,actualWindow,NativeWindowRoster.embed,Matrix.mul_apply,Matrix.one_apply,
          hx,hy] using he
      · intro z _ hz;simp [actualOldNativeFullWindowPad432,hx,hz]
    · rw [Matrix.mul_apply,Matrix.one_apply]
      have hxy:x≠y:=fun he=>hy (he ▸ hx)
      rw [Finset.sum_eq_zero]
      · simp [hxy]
      · intro z _
        by_cases hz:z∈O.patch i <;>
          simp [actualOldNativeFullWindowPad432,actualOldNativeFullWindowPadInverse432,hx,hy,hz]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single x]
    · simp [actualOldNativeFullWindowPad432,actualOldNativeFullWindowPadInverse432,hx,Matrix.one_apply]
    · intro z _ hz;simp [actualOldNativeFullWindowPad432,hx,hz.symm]
    · simp

theorem actualOldNativeFullWindowPadInverseEq432(hA:A.PosDef)(i:G):
    (actualOldNativeFullWindowPad432 A O i)⁻¹=
      actualOldNativeFullWindowPadInverse432 A O i:=
  Matrix.inv_eq_right_inv (actualOldNativeFullWindowPadInverseRight432 A O hA i)

/-- Exact all-column actual Rtilde including inactive
centers, zero outside genuine own-window. -/
theorem actualOldNativeFullWindowPadColumn432(hA:A.PosDef)(i x:G):
    actualRtilde A O 0 x i=(actualOldNativeFullWindowPad432 A O i)⁻¹ x i:=by
  rw [actualOldNativeFullWindowPadInverseEq432 A O hA i]
  have hi:=O.center i
  by_cases hx:x∈O.patch i
  · simp [actualRtilde,actualOldNativeFullWindowPadInverse432,hx,hi,NativeWindowRoster.index]
  · have hxy:x≠i:=fun he=>hx (he.symm ▸ hi)
    simp [actualRtilde,actualOldNativeFullWindowPadInverse432,hx,hxy]

end
end Step17Source.Occupied.Marked
