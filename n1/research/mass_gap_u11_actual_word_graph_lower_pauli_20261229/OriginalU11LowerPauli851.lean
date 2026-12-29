import XuGap.OriginalU11WordFlux851

/-! Physical U(t,y)=exp(i tH-i y·P) with unchanged real spatial
coordinates. The formal translation dual coordinates therefore use
(H,-P). The standard lower Pauli spinor on the same Hilbert space is
the epsilon-conjugate opposite-chirality column, not a sign change
in just the spatial momentum algebra. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D:Submodule ℂ H} (G:Superalgebra D)

def originalLowerP851 (j:Fin 4):Module.End ℂ D :=
  if j=0 then G.P j else -G.P j

def originalLowerQ851 (i:Fin 2):Module.End ℂ D :=
  if i=0 then G.bar 1 else -G.bar 0

def originalLowerBar851 (i:Fin 2):Module.End ℂ D :=
  if i=0 then G.Q 1 else -G.Q 0

theorem originalLowerMixed851 (i j:Fin 2):
    originalLowerQ851 G i * originalLowerBar851 G j +
      originalLowerBar851 G j * originalLowerQ851 G i =
      (2:ℂ) • bispinor (originalLowerP851 G) i j := by
  apply LinearMap.ext
  intro x
  fin_cases i <;> fin_cases j
  · have h := congrArg (fun A:Module.End ℂ D=>A x) (G.mixed 1 1)
    simp [bispinor,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply] at h
    simp [originalLowerQ851,originalLowerBar851,originalLowerP851,bispinor,
      LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply]
    rw [add_comm,h]
    module
  · have h := congrArg (fun A:Module.End ℂ D=>A x) (G.mixed 0 1)
    simp [bispinor,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply] at h
    simp [originalLowerQ851,originalLowerBar851,originalLowerP851,bispinor,
      LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.neg_apply]
    rw [←neg_add,add_comm,h]
    module
  · have h := congrArg (fun A:Module.End ℂ D=>A x) (G.mixed 1 0)
    simp [bispinor,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply] at h
    simp [originalLowerQ851,originalLowerBar851,originalLowerP851,bispinor,
      LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.neg_apply]
    rw [←neg_add,add_comm,h]
    module
  · have h := congrArg (fun A:Module.End ℂ D=>A x) (G.mixed 0 0)
    simp [bispinor,LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply] at h
    simp [originalLowerQ851,originalLowerBar851,originalLowerP851,bispinor,
      LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.neg_apply]
    rw [add_comm,h]

def originalLowerPauli851 : Superalgebra D where
  dense:=G.dense
  P:=originalLowerP851 G
  Q:=originalLowerQ851 G
  bar:=originalLowerBar851 G
  adj:=by
    intro i x y
    fin_cases i
    · simpa [originalLowerQ851,originalLowerBar851] using G.adj_bar 1 x y
    · simp [originalLowerQ851,originalLowerBar851,G.adj_bar]
  mixed:=originalLowerMixed851 G
  qq:=by
    intro i j
    apply LinearMap.ext
    intro x
    fin_cases i <;> fin_cases j <;> simp [originalLowerQ851,LinearMap.add_apply,
      Module.End.mul_apply,LinearMap.neg_apply]
    · exact congrArg (fun A:Module.End ℂ D=>A x) (G.bb 1 1)
    · rw [←neg_add,neg_eq_zero]
      exact congrArg (fun A:Module.End ℂ D=>A x) (G.bb 1 0)
    · rw [←neg_add,neg_eq_zero]
      exact congrArg (fun A:Module.End ℂ D=>A x) (G.bb 0 1)
    · exact congrArg (fun A:Module.End ℂ D=>A x) (G.bb 0 0)
  bb:=by
    intro i j
    apply LinearMap.ext
    intro x
    fin_cases i <;> fin_cases j <;> simp [originalLowerBar851,LinearMap.add_apply,
      Module.End.mul_apply,LinearMap.neg_apply]
    · exact congrArg (fun A:Module.End ℂ D=>A x) (G.qq 1 1)
    · rw [←neg_add,neg_eq_zero]
      exact congrArg (fun A:Module.End ℂ D=>A x) (G.qq 1 0)
    · rw [←neg_add,neg_eq_zero]
      exact congrArg (fun A:Module.End ℂ D=>A x) (G.qq 0 1)
    · exact congrArg (fun A:Module.End ℂ D=>A x) (G.qq 0 0)
  commQ:=by
    intro j i
    unfold originalLowerP851 originalLowerQ851
    split_ifs
    · exact G.commBar _ _
    · exact (G.commBar _ _).neg_right
    · exact (G.commBar _ _).neg_left
    · exact (G.commBar _ _).neg_left.neg_right
  commBar:=by
    intro j i
    unfold originalLowerP851 originalLowerBar851
    split_ifs
    · exact G.commQ _ _
    · exact (G.commQ _ _).neg_right
    · exact (G.commQ _ _).neg_left
    · exact (G.commQ _ _).neg_left.neg_right

theorem originalLowerVacuum851 (Ω:D) (hΩ:G.P 0 Ω=0) (i:Fin 2):
    (originalLowerPauli851 G).Q i Ω=0 ∧ (originalLowerPauli851 G).bar i Ω=0 := by
  apply (originalLowerPauli851 G).vacuum
  simpa [originalLowerPauli851,originalLowerP851] using hΩ

#print axioms XuGap.NativeSchwartz.originalLowerMixed851
#print axioms XuGap.NativeSchwartz.originalLowerPauli851
#print axioms XuGap.NativeSchwartz.originalLowerVacuum851
end XuGap.NativeSchwartz
