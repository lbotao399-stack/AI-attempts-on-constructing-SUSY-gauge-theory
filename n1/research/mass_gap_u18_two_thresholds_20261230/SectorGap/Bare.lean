import SectorGap.LorentzTest
import SectorGap.WordRoster
import SectorGap.WordDensity
import SectorGap.NoGauss
import XuGap.ActualCommonRNU18Registry

/-!
# Recover the original selected-fiber receiver

In the selected theory the odd smear is a specific first descendant.
Its nonvanishing follows from the charge and stress argument before
the use of a spectral gap. Uniqueness of the vacuum controls the zero
cut of every word, even before any positive threshold is available.
-/

noncomputable section
open GoT GoT.Ward XuGap Set
open scoped InnerProductSpace

namespace SectorGap.Register

variable {T : Theory} (M : Model T) (Fr : Frame M) (h : SYM T)

include h in
theorem odd_smear :
    ∃ (i : Bool × Lab T) (f : SpaceTest) (v : M.J.resolution.smooth),
      M.Z.fields.parity i = true ∧ HasCompactSupport (⇑f : Momentum → ℂ) ∧
      (M.Z.fields.smear i f).act v ≠ 0 := by
  obtain ⟨f,hf,hx⟩ := SectorGap.detects h
  have odd : T.par (T.lam 1) = -T.lam 1 := by
    rw [Theory.lam,par_δ h,show T.par T.φ = T.φ from (h.φ_scalar _).1]
  have hp : part T true (T.lam 1) = T.lam 1 := by
    simp [part,odd]
    module
  refine ⟨(true,lab T (T.lam 1) 0),f,M.Z.fields.vacuum,M.parity _,hf,?_⟩
  intro e
  have a := WardLib.ModelPinned.smear_pinned M true (T.lam 1) 0 f hf
    M.Z.fields.vacuum T.Ω M.vacuum
  rw [e,hp,WardLib.ModelCharges.ext_apply] at a
  simp only [if_true,zero_mul,zero_smul,add_zero,Submodule.coe_zero] at a
  have zero : T.field (T.lam 1) f T.Ω = 0 := Subtype.ext a.symm
  exact hx (by rw [zero,map_zero])

include h in
theorem bare :
    ActualPrimaryBareFiber (selected M.Z) (poincare M.Z.action) Fr.R.act (-1) where
  fixedTranslation x := M.J.fixed_of_ground M.Z.ground (splitPosition x)
  fixedLorentz := M.Z.fixed
  generator j x := (actualRNMomentumRegister_generator M.J j).derivative x
  central g := by rw [neg_one_mul,mul_neg_one]
  centralPosition x := (M.position (-1) x).trans (lorentz_neg_one x)
  centralSmear i f hf := by
    rw [smear,smear]
    exact center_smear M Fr i f hf
  translateAtom i f hf y v := by
    rw [smear,smear]
    exact shift_smear M i f hf y v
  transformAtom g i f hf v := by
    rw [smear,smear]
    exact rotate_smear M Fr h g i f hf v
  oddSmear := by
    obtain ⟨i,f,v,e,hf,n⟩ := odd_smear M h
    exact ⟨i,f,v,e,hf,by rw [smear]; exact n⟩

theorem zero_word (w : List ((selected M.Z).fields univ)) :
    M.J.cut 0 ((selected M.Z).word w) ∈
      Submodule.span ℂ ({(M.Z.fields.vacuum : T.H)} : Set T.H) := by
  rw [M.J.vacuum_projection _ M.Z.fields.normalized M.Z.ground M.Z.unique]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))

def roster (h : SYM T) (M : Model T) : ℕ → List ((selected M.Z).fields univ) :=
  letI := hilbert_countable h M
  (word_roster M.Z).choose

theorem roster_dense :
    Dense (↑(Submodule.span ℂ
      (range (fun n => ((selected M.Z).word (roster h M n) : T.H)))) : Set T.H) := by
  letI := hilbert_countable h M
  exact (word_roster M.Z).choose_spec

def registry : ActualRNU18Registry M.J (Lab T) SL2 where
  F := fields M.Z
  Q := Q M.Z
  B := B M.Z
  hS := laws M.Z
  T := M.Z.fields.grade.sign
  hInv := M.Z.fields.grade.involution
  hAdj := M.Z.fields.grade.hermitian
  hComm := grade_band M.Z
  Ω := M.Z.fields.vacuum
  hΩ := M.Z.fields.normalized
  hEven := M.Z.fields.evenVacuum
  hQ := odd_q M.Z
  hBar := odd_b M.Z
  hHom := homogeneous M.Z
  A := poincare M.Z.action
  a := Fr.R.act
  z := -1
  hBare := bare M Fr h
  w := roster h M
  hDense := roster_dense M h
  hWord n := zero_word M (roster h M n)

#print axioms SectorGap.Register.odd_smear
#print axioms SectorGap.Register.bare
#print axioms SectorGap.Register.zero_word
#print axioms SectorGap.Register.registry

end SectorGap.Register
