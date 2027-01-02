import Step05ActualNativeDirectFinePairFiniteModes432
import Step05ActualNativeA0AdmittedFullModes432

/-! Exact original direct physical coarse F/E signed quadratic pairing
on its own finite native mesh, with no fabricated fine alias step.
Use ordinary finite DFT inversion and exact signed physical mode Gram. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable (M:ℕ+)
local instance coarseFineModeM:NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeCoarsePhysicalFinePairModes432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 M)(A B:Link M.val→Fin 3→ℂ):
    rawTopNativeFinePairComplex432 steps row cut center A B=
      (M.val:ℂ)^4*∑a:HistAlias M.val,∑c:Fin 3,∑i:Fin 4,
        star (rawTopNativeCoarseFieldAmp432 A a i c)*
        (actualHistCurvatureK432 (actualOldDiagonalHistory432 steps) (actualOldMeshP432 a)*ᵥ
          (fun j=>rawTopNativeCoarseFieldAmp432 B a j c)) i:=by
  let U:=rawTopNativeCoarseFieldAmp432 A
  let V:=rawTopNativeCoarseFieldAmp432 B
  let W:=fun (a:HistAlias M.val)(e:Link M.val)(c:Fin 3)=>actualOldNativeDFT432 M a e.1*U a e.2 c
  let Z:=fun (a:HistAlias M.val)(e:Link M.val)(c:Fin 3)=>actualOldNativeDFT432 M a e.1*V a e.2 c
  have hW:A=fun e c=>∑a:HistAlias M.val,W a e c:=by
    funext e c
    exact rawTopNativeCoarseFieldExpansion432 A e c
  have hZ:B=fun e c=>∑a:HistAlias M.val,Z a e c:=by
    funext e c
    exact rawTopNativeCoarseFieldExpansion432 B e c
  nth_rw 1 [hW,hZ]
  rw [rawTopNativeFinePairComplexFiniteSum432]
  have hMode(a b:HistAlias M.val):rawTopNativeFinePairComplex432 steps row cut center (W a) (Z b)=
      if a=b then (M.val:ℂ)^4*∑c:Fin 3,∑i:Fin 4,
        star (U a i c)*(actualHistCurvatureK432 (actualOldDiagonalHistory432 steps) (actualOldMeshP432 a)*ᵥ(fun j=>V b j c)) i else 0:=by
    exact rawTopNativeFinePairComplexOnModes432 J steps hA hJ κmin hmin hκ row hRow cut center a b (fun j c=>U a j c) (fun j c=>V b j c)
  simp_rw [hMode]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [←Finset.mul_sum]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarsePhysicalFinePairModes432
