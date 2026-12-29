import XuGap.OriginalShortDisplacedGraph851
namespace XuGap.NativeSchwartz
noncomputable section
variable {Fp Fm Gp Gm:Type} [AddCommGroup Fp] [Module ℂ Fp] [AddCommGroup Fm] [Module ℂ Fm]
 [AddCommGroup Gp] [Module ℂ Gp] [AddCommGroup Gm] [Module ℂ Gm]
 (D:Fm→ₗ[ℂ]Gm) (U:Gp→ₗ[ℂ]Fp)
 (P:(Fp×Fm)→ₗ[ℂ]Fp×Fm) (H:(Gp×Gm)→ₗ[ℂ]Gp×Gm)
 (B:(Fp×Fm)→ₗ[ℂ]Fp×Fm)
 (A:((LinearMap.range P)×(LinearMap.ker H))≃ₗ[ℂ](Fp×Gm))
 (hA:∀ u:(LinearMap.range P),∀ w:(LinearMap.ker H),A (u,w)=originalShortAugFine851 D (B u.val)+originalShortAugCoarse851 U w.val)
include hA in
/-- Displaced compression split of Rectangular(3) gives the actual
creation open-end identity AF(1−M)=AG T AF in the full target. -/
theorem originalShortDisplacedCreationEnd851 (x:Fp×Fm):
    originalShortAugFine851 D (x-originalShortDisplacedM851 D P H B A x)=
      originalShortAugCoarse851 U (originalShortCompressT851 P H A (originalShortAugFine851 D x)):=by
  have h:=hA (A.symm (originalShortAugFine851 D x)).1 (A.symm (originalShortAugFine851 D x)).2
  have he:originalShortAugFine851 D (originalShortDisplacedM851 D P H B A x)+
    originalShortAugCoarse851 U (originalShortCompressT851 P H A (originalShortAugFine851 D x))=
    originalShortAugFine851 D x:=by
    simpa [originalShortDisplacedM851,originalShortCompressK851,originalShortCompressT851] using h.symm
  rw [map_sub]
  exact (eq_sub_of_add_eq ((add_comm _ _).trans he)).symm
include hA in
theorem originalShortDisplacedKcoarse851 (w:LinearMap.ker H):
    originalShortCompressK851 P H A (originalShortAugCoarse851 U w.val)=0:=by
  have he:=hA 0 w
  simp only [Submodule.coe_zero,map_zero,zero_add] at he
  have hi:=congrArg A.symm he
  simp only [LinearEquiv.symm_apply_apply] at hi
  simpa [originalShortCompressK851] using congrArg (fun z:(LinearMap.range P)×(LinearMap.ker H)=>z.1.val) hi.symm
variable (hH2:∀ x,H (H x)=H x)
include hA hH2 in
/-- K AG on the coarse empty complement vanishes; thus the original
removal covector maps to Eh† from the same compression, no separately
fitted second end. -/
theorem originalShortDisplacedCoarseHole851 (z:Gp×Gm):
    originalShortCompressK851 P H A (originalShortAugCoarse851 U z)=
      originalShortCompressK851 P H A (originalShortAugCoarse851 U (H z)):=by
  have h: z-H z∈LinearMap.ker H:=by
    change H (z-H z)=0
    rw [map_sub,hH2,sub_self]
  have he:=originalShortDisplacedKcoarse851 D U P H B A hA ⟨z-H z,h⟩
  change originalShortCompressK851 P H A (originalShortAugCoarse851 U (z-H z))=0 at he
  rw [map_sub,map_sub,sub_eq_zero] at he
  exact he
#print axioms originalShortDisplacedCreationEnd851
#print axioms originalShortDisplacedKcoarse851
#print axioms originalShortDisplacedCoarseHole851
end
end XuGap.NativeSchwartz
