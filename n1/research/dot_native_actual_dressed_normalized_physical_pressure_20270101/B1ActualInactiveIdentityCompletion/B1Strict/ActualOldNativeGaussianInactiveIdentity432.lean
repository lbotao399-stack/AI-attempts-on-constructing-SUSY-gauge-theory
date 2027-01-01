import ActualOldNativePhysicalWindowResidualUnified432
/-! Identity completion on original selected inactive physical columns.
The full actual Gram and every actual own-window inverse read carry
literal identity rows/columns there, not an imposed new Gaussian law. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPrincipalGramSpectral851
open scoped BigOperators Matrix
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeSelectedGramInactive432(w:Windows I G)(A:Rows G R)
    (x:G)(hx:x∉w.active)(y:G):
    fullSelectedGram w A x y=(1:Matrix G G ℝ) x y∧
      fullSelectedGram w A y x=(1:Matrix G G ℝ) y x:=by
  constructor
  · simp [fullSelectedGram,Windows.coeff,hx,Matrix.one_apply]
  · by_cases h:y=x
    · subst y
      simp [fullSelectedGram,Windows.coeff,hx,Matrix.one_apply]
    · simp [fullSelectedGram,Windows.coeff,hx,Matrix.one_apply,h]
theorem actualOldNativeSelectedLocalGramInactive432(w:Windows I G)(A:Rows G R)
    (O:NativeWindowRoster G)(i:G)(x:O.patch i)(hx:(x:G)∉w.active)(y:O.patch i):
    actualLocalGram (fullSelectedGram w A) O 0 i x y=(1:Matrix (O.patch i) (O.patch i) ℝ) x y∧
      actualLocalGram (fullSelectedGram w A) O 0 i y x=(1:Matrix (O.patch i) (O.patch i) ℝ) y x:=by
  have h:=actualOldNativeSelectedGramInactive432 w A x hx y
  simpa [actualLocalGram,actualWindow,NativeWindowRoster.embed,Matrix.one_apply] using h
theorem actualOldNativeSelectedLocalInvInactive432(w:Windows I G)(A:Rows G R)
    (hG:(fullSelectedGram w A).PosDef)(O:NativeWindowRoster G)(i:G)
    (x:O.patch i)(hx:(x:G)∉w.active)(y:O.patch i):
    (actualLocalGram (fullSelectedGram w A) O 0 i)⁻¹ x y=(1:Matrix (O.patch i) (O.patch i) ℝ) x y∧
      (actualLocalGram (fullSelectedGram w A) O 0 i)⁻¹ y x=(1:Matrix (O.patch i) (O.patch i) ℝ) y x:=by
  let H:=actualLocalGram (fullSelectedGram w A) O 0 i
  have hH:H.PosDef:=actualLocalGramPosDef _ hG O 0 (by norm_num) i
  have hInv:H*H⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  have hInv':H⁻¹*H=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  have hRow(z:O.patch i):H x z=(1:Matrix (O.patch i) (O.patch i) ℝ) x z:=(actualOldNativeSelectedLocalGramInactive432 w A O i x hx z).1
  have hCol(z:O.patch i):H z x=(1:Matrix (O.patch i) (O.patch i) ℝ) z x:=(actualOldNativeSelectedLocalGramInactive432 w A O i x hx z).2
  have he:=congrArg (fun Q:Matrix (O.patch i) (O.patch i) ℝ=>Q x y) hInv
  have he':=congrArg (fun Q:Matrix (O.patch i) (O.patch i) ℝ=>Q y x) hInv'
  constructor
  · calc
      (H⁻¹) x y=((1:Matrix (O.patch i) (O.patch i) ℝ)*H⁻¹) x y:=by rw [Matrix.one_mul]
      _=(H*H⁻¹) x y:=by simp only [Matrix.mul_apply,hRow]
      _=_:=he
  · calc
      (H⁻¹) y x=(H⁻¹*(1:Matrix (O.patch i) (O.patch i) ℝ)) y x:=by rw [Matrix.mul_one]
      _=(H⁻¹*H) y x:=by simp only [Matrix.mul_apply,hCol]
      _=_:=he'
theorem actualOldNativeSelectedRtildeInactive432(w:Windows I G)(A:Rows G R)
    (hG:(fullSelectedGram w A).PosDef)(O:NativeWindowRoster G)
    (x:G)(hx:x∉w.active)(i:G):
    actualRtilde (fullSelectedGram w A) O 0 x i=(1:Matrix G G ℝ) x i∧
      actualRtilde (fullSelectedGram w A) O 0 i x=(1:Matrix G G ℝ) i x:=by
  constructor
  · unfold actualRtilde
    split_ifs with h
    · have hv:((⟨x,h⟩:O.patch i):G)∉w.active:=hx
      simpa [NativeWindowRoster.index,Matrix.one_apply] using
        (actualOldNativeSelectedLocalInvInactive432 w A hG O i ⟨x,h⟩ hv (O.index i)).1
    · have hn:x≠i:=fun he=>h (by simpa [he] using O.center i)
      simp [Matrix.one_apply,hn]
  · unfold actualRtilde
    split_ifs with h
    · have hv:((O.index x):G)∉w.active:=hx
      simpa [NativeWindowRoster.index,Matrix.one_apply] using
        (actualOldNativeSelectedLocalInvInactive432 w A hG O x (O.index x) hv ⟨i,h⟩).2
    · have hn:i≠x:=fun he=>h (by simpa [he] using O.center x)
      simp [Matrix.one_apply,hn]
theorem actualOldNativeSelectedSymCovInactive432(w:Windows I G)(A:Rows G R)
    (hG:(fullSelectedGram w A).PosDef)(O:NativeWindowRoster G)
    (x:G)(hx:x∉w.active)(i:G):
    actualSymCovariance (fullSelectedGram w A) O x i=(1:Matrix G G ℝ) x i∧
      actualSymCovariance (fullSelectedGram w A) O i x=(1:Matrix G G ℝ) i x:=by
  obtain ⟨h1,h2⟩:=actualOldNativeSelectedRtildeInactive432 w A hG O x hx i
  unfold actualSymCovariance
  by_cases h:x=i
  · subst i
    simp [h1,Matrix.one_apply] <;> norm_num
  · simp [h1,h2,Matrix.one_apply,h,Ne.symm h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedGramInactive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedSymCovInactive432
