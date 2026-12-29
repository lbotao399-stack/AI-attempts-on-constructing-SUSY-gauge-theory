import XuGap.OriginalShortFlatGraph851
namespace XuGap.NativeSchwartz
noncomputable section
variable {Fp Fm Gp Gm:Type} [AddCommGroup Fp] [Module ℂ Fp] [AddCommGroup Fm] [Module ℂ Fm]
 [AddCommGroup Gp] [Module ℂ Gp] [AddCommGroup Gm] [Module ℂ Gm]
 (D:Fm→ₗ[ℂ]Gm) (U:Gp→ₗ[ℂ]Fp)
 (P:(Fp×Fm)→ₗ[ℂ]Fp×Fm) (H:(Gp×Gm)→ₗ[ℂ]Gp×Gm)
 (B:(Fp×Fm)→ₗ[ℂ]Fp×Fm)
 (A:((LinearMap.range P)×(LinearMap.ker H))≃ₗ[ℂ](Fp×Gm))
 (hA:∀ u:(LinearMap.range P),∀ w:(LinearMap.ker H),A (u,w)=originalShortAugFine851 D (B u.val)+originalShortAugCoarse851 U w.val)
/-- Actual curved M=B K A_F for the original displaced graph B ranP.
One original compressed inverse, not a second position pairing. -/
def originalShortDisplacedM851:(Fp×Fm)→ₗ[ℂ]Fp×Fm:=
  B.comp ((originalShortCompressK851 P H A).comp (originalShortAugFine851 D))
include hA in
theorem originalShortDisplacedK851 (u:LinearMap.range P):
    originalShortCompressK851 P H A (originalShortAugFine851 D (B u.val))=u.val:=by
  have he:=hA u 0
  simp only [Submodule.coe_zero,map_zero,add_zero] at he
  have hi:=congrArg A.symm he
  simp only [LinearEquiv.symm_apply_apply] at hi
  simpa [originalShortCompressK851] using congrArg (fun z:(LinearMap.range P)×(LinearMap.ker H)=>z.1.val) hi.symm
/-- Range is exactly the original displaced occupied space, regardless
of whether the original undisplaced P fixes the new range. -/
theorem originalShortDisplacedM_range851 (x:Fp×Fm):
    originalShortDisplacedM851 D P H B A x∈LinearMap.range (B.comp P):=by
  have h:(originalShortCompressK851 P H A (originalShortAugFine851 D x))∈LinearMap.range P:=
    (A.symm (originalShortAugFine851 D x)).1.property
  rcases h with ⟨u,hu⟩
  exact ⟨u,by simp [originalShortDisplacedM851,hu]⟩
include hA in
theorem originalShortDisplacedM_fix851 (x:Fp×Fm):
    originalShortDisplacedM851 D P H B A (B (P x))=B (P x):=by
  unfold originalShortDisplacedM851
  simp only [LinearMap.comp_apply]
  rw [originalShortDisplacedK851 D U P H B A hA ⟨P x,LinearMap.mem_range_self P x⟩]
include hA in
theorem originalShortDisplacedM_idem851 (x:Fp×Fm):
    originalShortDisplacedM851 D P H B A (originalShortDisplacedM851 D P H B A x)=originalShortDisplacedM851 D P H B A x:=by
  obtain ⟨u,hu⟩:=originalShortDisplacedM_range851 D P H B A x
  rw [←hu]
  exact originalShortDisplacedM_fix851 D U P H B A hA u
#print axioms originalShortDisplacedK851
#print axioms originalShortDisplacedM_range851
#print axioms originalShortDisplacedM_fix851
#print axioms originalShortDisplacedM_idem851
end
end XuGap.NativeSchwartz
