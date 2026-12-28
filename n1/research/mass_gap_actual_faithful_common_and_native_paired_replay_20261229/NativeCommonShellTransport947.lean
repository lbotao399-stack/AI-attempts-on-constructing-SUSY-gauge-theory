import XuGap.NativeCommonRotationTransport947
import XuGap.RotationCollision

noncomputable section
namespace XuGap
open Filter
variable {V W T Y I : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup Y] [Module ℂ Y]

/-- Keep the same shell family and the same test; change only its field
label via the actual faithful equivalence. -/
def commonPullMiddle (e : V ≃ₗ[ℂ] W) (φ : T →ₗ[ℂ] W →ₗ[ℂ] Y) :
    T →ₗ[ℂ] V →ₗ[ℂ] Y where
  toFun t := (φ t).comp e.toLinearMap
  map_add' u v := by ext x; simp
  map_smul' c t := by ext x; simp

@[simp] theorem commonPullMiddle_apply (e : V ≃ₗ[ℂ] W)
    (φ : T →ₗ[ℂ] W →ₗ[ℂ] Y) (t : T) (v : V) :
    commonPullMiddle e φ t v = φ t (e v) := rfl

@[simp] theorem RotationFields.onFaithful_Tpp (R : RotationFields W)
    (e : V ≃ₗ[ℂ] W) (i k : Fin 2) :
    e ((R.onFaithful e).Tpp i k) = R.Tpp i k := by
  simp [RotationFields.Tpp,RotationFields.A,RotationFields.onFaithful]

@[simp] theorem RotationFields.onFaithful_Tmm (R : RotationFields W)
    (e : V ≃ₗ[ℂ] W) (i k : Fin 2) :
    e ((R.onFaithful e).Tmm i k) = R.Tmm i k := by
  simp [RotationFields.Tmm,RotationFields.onFaithful]

@[simp] theorem RotationFields.onFaithful_Tpm (R : RotationFields W)
    (e : V ≃ₗ[ℂ] W) (i k : Fin 2) :
    e ((R.onFaithful e).Tpm i k) = R.Tpm i k := by
  simp [RotationFields.Tpm,RotationFields.metricTrace,RotationFields.mixed,
    RotationFields.onFaithful]

theorem RotationFields.onFaithful_flux (R : RotationFields W)
    (F : RotationTests T) (φ : T →ₗ[ℂ] W →ₗ[ℂ] Y) (e : V ≃ₗ[ℂ] W) :
    (R.onFaithful e).flux F (commonPullMiddle e φ) = R.flux F φ := by
  simp [RotationFields.flux,RotationFields.fluxRow]

variable {R : RotationFields W} {F : RotationTests T}
  {φ : T →ₗ[ℂ] W →ₗ[ℂ] Y}

def RotationShell.onFaithful (S : RotationShell R F φ I) (e : V ≃ₗ[ℂ] W) :
    RotationShell (R.onFaithful e) F (commonPullMiddle e φ) I where
  qShell := S.qShell
  sign := S.sign
  rotation := commonPullEnd e S.rotation
  c := S.c
  hc := S.hc
  hq h v := by simpa [RotationFields.onFaithful] using S.hq h (e v)
  hp i h v := by simpa [RotationFields.onFaithful] using S.hp i h (e v)
  hd i h v := by simpa [RotationFields.onFaithful] using S.hd i h (e v)
  eval := S.eval.comp e.toLinearMap
  separates := S.separates.comp e.injective
  probe n := commonPullMiddle e (S.probe n)
  move := S.move
  pointWard v i := by
    simpa [RotationFields.onFaithful] using S.pointWard (e v) i
  shellWard A O i := by
    simpa [RotationFields.onFaithful] using S.shellWard A (e O) i
  rotationWard O i := by
    simpa [RotationFields.onFaithful_flux] using S.rotationWard (e O) i
  wilson A O := by
    obtain ⟨E,hE,X,hX⟩ := S.wilson A (e O)
    letI := hE
    let L : Submodule ℂ V := E.map e.symm.toLinearMap
    let X' (n : ℕ) : L := ⟨e.symm ((X n : E) : W),⟨(X n : W),(X n).property,rfl⟩⟩
    refine ⟨L,inferInstance,X',?_⟩
    intro i
    simpa [X'] using hX i

#print axioms XuGap.commonPullMiddle_apply
#print axioms XuGap.RotationFields.onFaithful_Tpp
#print axioms XuGap.RotationFields.onFaithful_Tmm
#print axioms XuGap.RotationFields.onFaithful_Tpm
#print axioms XuGap.RotationFields.onFaithful_flux
#print axioms XuGap.RotationShell.onFaithful
end XuGap
