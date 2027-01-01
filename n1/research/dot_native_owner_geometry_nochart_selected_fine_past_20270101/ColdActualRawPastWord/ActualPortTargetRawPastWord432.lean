import ActualPortTargetRawPastGeometry432
import ActualPortMarkedBilinearLiteral432
/-! The actual physical local raw target field and whole ordered word
depend only on true closed past links and past gluino generators,
with the literal bilinear contact retained. This is a raw finite
source statement, not the actual generated retained Y or full InPast
(tame and fitted support still needed). -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

def actualPortTargetPastGrass432(N:Side)[LinearOrder (Tx N (Fin 3))]:
    Subalgebra ℂ (actualPortGrass432 (Tx N (Fin 3))) :=
  Algebra.adjoin ℂ {g | ∃ (x:Site N)(b:SpinIdx)(a:Fin 3),(x 3).valMinAbs<0 ∧ g=actualPortGrassGen432 (x,b,a)}

theorem actualPortTargetRawPastGenerator432(x:Site N)(hx:(x 3).valMinAbs<0)(b:SpinIdx)(a:Fin 3):
    actualPortGrassGen432 (x,b,a)∈actualPortTargetPastGrass432 N:=
  Algebra.subset_adjoin ⟨x,b,a,hx,rfl⟩

theorem actualPortTargetRawPastLocalMem432(V:TargetNativeGaugeField (N*2))(x:Site N)
    (hx:(x 3).valMinAbs<0)(l:ActualPortFieldLight432):
    actualPortLocalTargetField432 V x l∈actualPortTargetPastGrass432 N:=by
  let A:=actualPortTargetPastGrass432 N
  cases l with
  | strength rho sigma b=>
    simp only [actualPortLocalTargetField432]
    exact A.sum_mem fun a _=>A.smul_mem (actualPortTargetRawPastGenerator432 x hx b a) _
  | bilinear upper=>
    simp only [actualPortLocalTargetField432]
    rw [actualPortMarkedBilinearLiteral432]
    apply A.sub_mem
    · exact A.sum_mem fun b _=>A.sum_mem fun d _=>A.sum_mem fun a _=>A.sum_mem fun c _=>
        A.smul_mem (A.mul_mem (actualPortTargetRawPastGenerator432 x hx b a)
          (actualPortTargetRawPastGenerator432 x hx d c)) _
    · rw [←Nat.cast_smul_eq_nsmul ℂ]
      exact A.smul_mem A.one_mem _

theorem actualPortTargetRawPastLocalLinks432(U V:TargetNativeGaugeField (N*2))
    (h:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)(x:Site N)
    (hx:(x 3).valMinAbs<0)(l:ActualPortFieldLight432):
    actualPortLocalTargetField432 U x l=actualPortLocalTargetField432 V x l:=by
  cases l with
  | bilinear _=>rfl
  | strength rho sigma b=>
    simp only [actualPortLocalTargetField432]
    apply Finset.sum_congr rfl
    intro a ha
    rw [actualPortTargetPastStrength432 x hx U V h rho sigma a]

theorem actualPortTargetRawPastWordMem432(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432))(hw:∀a∈w,(a.1 3).valMinAbs<0):
    actualPortTargetWord432 V Z w∈actualPortTargetPastGrass432 N:=by
  let A:=actualPortTargetPastGrass432 N
  unfold actualPortTargetWord432
  induction w with
  | nil=>exact A.one_mem
  | cons a w ih=>
    simp only [List.map_cons,List.prod_cons]
    apply A.mul_mem
    · exact A.sum_mem fun l _=>A.smul_mem (actualPortTargetRawPastLocalMem432 V a.1 (hw a (by simp)) l) _
    · exact ih fun b hb=>hw b (by simp [hb])

theorem actualPortTargetRawPastWordLinks432(U V:TargetNativeGaugeField (N*2))
    (h:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432))(hw:∀a∈w,(a.1 3).valMinAbs<0):
    actualPortTargetWord432 U Z w=actualPortTargetWord432 V Z w:=by
  unfold actualPortTargetWord432
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  apply Finset.sum_congr rfl
  intro l hl
  rw [actualPortTargetRawPastLocalLinks432 U V h a.1 (hw a ha) l]
end
end Paper
#print axioms Paper.actualPortTargetRawPastGenerator432
#print axioms Paper.actualPortTargetRawPastLocalMem432
#print axioms Paper.actualPortTargetRawPastLocalLinks432
#print axioms Paper.actualPortTargetRawPastWordMem432
#print axioms Paper.actualPortTargetRawPastWordLinks432
