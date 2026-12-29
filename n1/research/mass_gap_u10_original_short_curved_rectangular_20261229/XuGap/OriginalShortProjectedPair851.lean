import XuGap.OriginalShortFlatGraph851
namespace XuGap.NativeSchwartz
noncomputable section
variable {Fp Fm Gp Gm:Type} [AddCommGroup Fp] [Module ℂ Fp] [AddCommGroup Fm] [Module ℂ Fm]
 [AddCommGroup Gp] [Module ℂ Gp] [AddCommGroup Gm] [Module ℂ Gm]
 (X:Fp→ₗ[ℂ]Fm) (Xc:Gp→ₗ[ℂ]Gm) (U:Gp→ₗ[ℂ]Fp) (D:Fm→ₗ[ℂ]Gm)
 (P:(Fp×Fm)→ₗ[ℂ]Fp×Fm) (H:(Gp×Gm)→ₗ[ℂ]Gp×Gm)
 (hP:∀ x,P (originalShortGraphRead851 X x)=originalShortGraphRead851 X x)
 (hPg:∀ x,(P x).2=X (P x).1)
 (hH:∀ x,H (originalShortGraphRead851 Xc x)=originalShortGraphRead851 Xc x)
 (hGraph:∀ z,Xc z=D (X (U z)))
 (A:((LinearMap.range P)×(LinearMap.ker H))≃ₗ[ℂ](Fp×Gm))
 (hA:∀ u:(LinearMap.range P),∀ w:(LinearMap.ker H),A (u,w)=originalShortAugFine851 D u.val+originalShortAugCoarse851 U w.val)
local notation "M"=>originalShortFlatM851 D P H A
local notation "Eₕ"=>originalShortFlatEh851 U P H A
local notation "Eₚ"=>originalShortFlatEp851 D P H A
local notation "Gf"=>originalShortGraphRead851 X
local notation "Gc"=>originalShortGraphRead851 Xc
include hP hPg hH hGraph hA in
/-- Exact Phase(2) raw first-pair identity from the literal flat
rectangular compression, coarse graph and open ends. -/
theorem originalShortRawPair851 (x:Fp×Fm):
    Gf x=M x+Eₕ (Gc (Eₚ x)):=by
  have hs:=originalShortAugSplit851 (D:=D) (U:=U) (P:=P) (H:=H) (A:=A) (hA:=hA) (originalShortAugFine851 D x)
  have hfirst: (M x).1+U (Eₚ x).1=x.1:=by
    simpa [originalShortFlatM851,originalShortFlatEp851,originalShortAugFine851,
      originalShortAugCoarse851] using congrArg Prod.fst hs
  have hMgraph: (M x).2=X (M x).1:=
    originalShortK_graph851 (X:=X) (P:=P) (H:=H) (A:=A) (hPg:=hPg) (originalShortAugFine851 D x)
  have hEg:Eₕ (Gc (Eₚ x))=Gf (U (Eₚ x).1,0):=by
    unfold originalShortFlatEh851
    simp only [LinearMap.comp_apply,hH]
    exact (originalShortGraphTransfer851 (X:=X) (Xc:=Xc) (D:=D) (U:=U) (P:=P) (H:=H) (hP:=hP) (hGraph:=hGraph) (A:=A) (hA:=hA) (Eₚ x)).1
  rw [hEg]
  apply Prod.ext
  · exact hfirst.symm
  · change X x.1=(M x).2+X (U (Eₚ x).1)
    rw [hMgraph,←map_add,hfirst]
include hP hPg hH hGraph hA in
/-- Actual Phase(2) projected pair. The same P,H and same original
compression are used at both ends; the internal contraction is M-P,
not the raw plus-bra M. -/
theorem originalShortProjectedPair851 (x:Fp×Fm):
    Gf x-P x = M x-P x+Eₕ (Gc (Eₚ x)-H (Eₚ x)):=by
  have hker:H (Eₚ x)=0:=originalShortT_ker851 P H A (originalShortAugFine851 D x)
  rw [hker,sub_zero,originalShortRawPair851 X Xc U D P H hP hPg hH hGraph A hA]
  abel
include hP hPg hA in
/-- Projected input letter uses the actual complement before the
normalized raw pair is evaluated. Hence P M (1-P)=M-P, exactly. -/
theorem originalShortInternalProjected851 (x:Fp×Fm):
    P (M (x-P x))=M x-P x:=by
  have hm:M (P x)=P x:=(originalShortCompressFine851 (D:=D) (U:=U) (P:=P) (H:=H) (A:=A) (hA:=hA)
     ⟨P x,LinearMap.mem_range_self P x⟩).1
  have hMfix (z:Fp×Fm):P (M z)=M z:=by
    have hg: Gf (M z)=M z:=by
      apply Prod.ext
      · rfl
      · exact (originalShortK_graph851 (X:=X) (P:=P) (H:=H) (A:=A) (hPg:=hPg) (originalShortAugFine851 D z)).symm
    rw [←hg,hP]
  rw [hMfix,map_sub,hm]
include hP hPg in
/-- The raw graph expectation on the actual projected letters uses
Gf-P. This is the same raw-versus-projected distinction in Phase(1). -/
theorem originalShortGraphProjected851 (x:Fp×Fm):
    P (Gf (x-P x))=Gf x-P x:=by
  rw [hP,map_sub]
  congr 1
  apply Prod.ext
  · rfl
  · exact (hPg x).symm
#print axioms originalShortRawPair851
#print axioms originalShortProjectedPair851
#print axioms originalShortInternalProjected851
#print axioms originalShortGraphProjected851
end
end XuGap.NativeSchwartz
