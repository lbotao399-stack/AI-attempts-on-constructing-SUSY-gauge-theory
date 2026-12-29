import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel
namespace XuGap.NativeSchwartz
noncomputable section
variable {Fp Fm Gp Gm:Type} [AddCommGroup Fp] [Module ℂ Fp] [AddCommGroup Fm] [Module ℂ Fm]
 [AddCommGroup Gp] [Module ℂ Gp] [AddCommGroup Gm] [Module ℂ Gm]
 (X:Fp→ₗ[ℂ]Fm) (Xc:Gp→ₗ[ℂ]Gm) (U:Gp→ₗ[ℂ]Fp) (D:Fm→ₗ[ℂ]Gm)
/-- Fine and coarse raw plus-bra graph readings, no normalization of the
spanning occupied columns. -/
def originalShortGraphRead851 {A B:Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (Y:A→ₗ[ℂ]B):A×B→ₗ[ℂ]A×B:=
  (LinearMap.fst ℂ A B).prod (Y.comp (LinearMap.fst ℂ A B))
def originalShortAugFine851:Fp×Fm→ₗ[ℂ]Fp×Gm:=
  (LinearMap.fst ℂ Fp Fm).prod (D.comp (LinearMap.snd ℂ Fp Fm))
def originalShortAugCoarse851:Gp×Gm→ₗ[ℂ]Fp×Gm:=
  (U.comp (LinearMap.fst ℂ Gp Gm)).prod (LinearMap.snd ℂ Gp Gm)
variable (P:(Fp×Fm)→ₗ[ℂ]Fp×Fm) (H:(Gp×Gm)→ₗ[ℂ]Gp×Gm)
 (hP:∀ x,P (originalShortGraphRead851 X x)=originalShortGraphRead851 X x)
 (hPg:∀ x,(P x).2=X (P x).1)
 (hH:∀ x,H (originalShortGraphRead851 Xc x)=originalShortGraphRead851 Xc x)
 (hHg:∀ x,(H x).2=Xc (H x).1)
 (hGraph:∀ z,Xc z=D (X (U z)))
/- Exact original augmented compression of Rectangular(3), assumed
invertible on the actual flat band, not a chosen alternate inverse. -/
variable (A:((LinearMap.range P)×(LinearMap.ker H))≃ₗ[ℂ](Fp×Gm))
 (hA:∀ u:(LinearMap.range P),∀ w:(LinearMap.ker H),A (u,w)=originalShortAugFine851 D u.val+originalShortAugCoarse851 U w.val)
def originalShortCompressK851:(Fp×Gm)→ₗ[ℂ]Fp×Fm:=
  (LinearMap.range P).subtype.comp ((LinearMap.fst ℂ (LinearMap.range P) (LinearMap.ker H)).comp A.symm.toLinearMap)
def originalShortCompressT851:(Fp×Gm)→ₗ[ℂ]Gp×Gm:=
  (LinearMap.ker H).subtype.comp ((LinearMap.snd ℂ (LinearMap.range P) (LinearMap.ker H)).comp A.symm.toLinearMap)
def originalShortFlatM851:(Fp×Fm)→ₗ[ℂ]Fp×Fm:=
  (originalShortCompressK851 P H A).comp (originalShortAugFine851 D)
def originalShortFlatEh851:(Gp×Gm)→ₗ[ℂ]Fp×Fm:=
  (originalShortCompressK851 P H A).comp ((originalShortAugCoarse851 U).comp H)
def originalShortFlatEp851:(Fp×Fm)→ₗ[ℂ]Gp×Gm:=
  (originalShortCompressT851 P H A).comp (originalShortAugFine851 D)
include hA in
/-- The one actual augmented inverse gives the exact two output blocks
of every raw column, prior to any projected-letter subtraction. -/
theorem originalShortAugSplit851 (v:Fp×Gm):
    originalShortAugFine851 D (originalShortCompressK851 P H A v)+
      originalShortAugCoarse851 U (originalShortCompressT851 P H A v)=v:=by
  have he:=hA (A.symm v).1 (A.symm v).2
  simpa [originalShortCompressK851,originalShortCompressT851] using he.symm
include hA in
theorem originalShortCompressFine851 (u:(LinearMap.range P)):
    originalShortCompressK851 P H A (originalShortAugFine851 D u.val)=u.val ∧
    originalShortCompressT851 P H A (originalShortAugFine851 D u.val)=0:=by
  have he:=hA u 0
  simp only [Submodule.coe_zero,map_zero,add_zero] at he
  have hi:=congrArg A.symm he
  simp only [LinearEquiv.symm_apply_apply] at hi
  constructor
  · simpa [originalShortCompressK851] using congrArg (fun z:(LinearMap.range P)×(LinearMap.ker H)=>z.1.val) hi.symm
  · simpa [originalShortCompressT851] using congrArg (fun z:(LinearMap.range P)×(LinearMap.ker H)=>z.2.val) hi.symm

include hPg in
theorem originalShortK_graph851 (v:Fp×Gm):
    (originalShortCompressK851 P H A v).2=X (originalShortCompressK851 P H A v).1:=by
  obtain ⟨x,hx⟩:originalShortCompressK851 P H A v∈(LinearMap.range P):= (A.symm v).1.property
  rw [←hx];exact hPg x

theorem originalShortT_ker851 (v:Fp×Gm):H (originalShortCompressT851 P H A v)=0:=
  (A.symm v).2.property
include hP hA hGraph in
/-- Spin-history coarse graph recursion Xc=D X U supplies zero
residual graph for the *same* compression at zero displacement. -/
theorem originalShortGraphTransfer851 (g:Gp×Gm):
    originalShortCompressK851 P H A (originalShortAugCoarse851 U (originalShortGraphRead851 Xc g))=
      originalShortGraphRead851 X (U g.1,0) ∧
    originalShortCompressT851 P H A (originalShortAugCoarse851 U (originalShortGraphRead851 Xc g))=0:=by
  let v:=originalShortGraphRead851 X (U g.1,0)
  have hv:v∈(LinearMap.range P):=⟨v,hP _⟩
  have he:originalShortAugCoarse851 U (originalShortGraphRead851 Xc g)=originalShortAugFine851 D v:=by
    apply Prod.ext
    · rfl
    · exact hGraph g.1
  rw [he]
  exact originalShortCompressFine851 (D:=D) (U:=U) (P:=P) (H:=H) (A:=A) (hA:=hA) ⟨v,hv⟩
#print axioms originalShortAugSplit851
#print axioms originalShortCompressFine851
#print axioms originalShortK_graph851
#print axioms originalShortGraphTransfer851
end
end XuGap.NativeSchwartz
