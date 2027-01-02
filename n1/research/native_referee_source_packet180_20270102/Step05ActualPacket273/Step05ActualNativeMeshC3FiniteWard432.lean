import Step05ActualNativeMeshReadPredecessor432

/-! Finite local divergence for either nonanchor numbered original C3
mesh coefficient. Translation by the actual cut+1 and the last zero
anchor is retained exactly; each term is the actual positive or true
predecessor stored slot. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {M:ℕ+}
local instance meshWardM:NeZero M.val:=⟨M.ne_zero⟩
variable {R:Type}[Fintype R]
local notation "Z"=>Link M.val×Fin 3
local instance meshWardDecEq:DecidableEq Z:=Classical.decEq _

def rawTopNativeMeshC3RootedCoefficient432(T:R→(Fin 3→Z)→ℝ)(cut:RawTopOrdinaryCoordinate432 M)
    (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  rawTopNativeSymRootedCoefficient432 T (fun j=>rawTopNativeMeshReadSlot432 (M:=M) cut
    (Fin.snoc (α:=fun _=>LiftVector) z 0 j) (i j) (c j))

theorem rawTopNativeMeshC3FiniteWard432(T:R→(Fin 3→Z)→ℝ)(cut:RawTopOrdinaryCoordinate432 M)
    (hWard:∀s:Fin 3,∀p:Fin 3→Z,∀q:RawTopOriginalGaugeSite432 M,
      (∑j:Z,rawTopOriginalRfine432 M j q*rawTopNativeSymRootedCoefficient432 T (Function.update p s j))=0)
    (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3)(s:Fin 2):
    (∑μ:Fin 4,
      (rawTopNativeMeshC3RootedCoefficient432 T cut z (Function.update i s.castSucc μ) c-
       rawTopNativeMeshC3RootedCoefficient432 T cut (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ)))
        (Function.update i s.castSucc μ) c))=0:=by
  let p:Fin 3→Z:=fun j=>rawTopNativeMeshReadSlot432 (M:=M) cut (Fin.snoc (α:=fun _=>LiftVector) z 0 j) (i j) (c j)
  let x:Site M.val:=(p s.castSucc).1.1
  let q:RawTopOriginalGaugeSite432 M:=(x,c s.castSucc)
  have h:=rawTopNativeFiniteCubicWardDivergence432 T s.castSucc p q (hWard s.castSucc p q)
  have hp(μ:Fin 4):(fun j=>rawTopNativeMeshReadSlot432 (M:=M) cut (Fin.snoc (α:=fun _=>LiftVector) z 0 j)
      (Function.update i s.castSucc μ j) (c j))=Function.update p s.castSucc ((q.1,μ),q.2):=by
    funext j
    by_cases hj:j=s.castSucc
    · subst j
      simp [q,x,p,rawTopNativeMeshReadSlot432]
    · simp only [Function.update_of_ne hj,p]
  have hm(μ:Fin 4):(fun j=>rawTopNativeMeshReadSlot432 (M:=M) cut
      (Fin.snoc (α:=fun _=>LiftVector) (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ))) 0 j)
      (Function.update i s.castSucc μ j) (c j))=
      Function.update p s.castSucc ((retreat q.1 μ,μ),q.2):=by
    funext j
    refine Fin.lastCases ?_ (fun t=>?_) j
    · have ht:(2:Fin 3)≠s.castSucc:=(Fin.castSucc_ne_last s).symm
      simp [Function.update_of_ne ht,p]
    · by_cases ht:t=s
      · subst t
        rw [Fin.snoc_castSucc,Function.update_self,Function.update_self,Function.update_self,rawTopNativeMeshReadPredecessor432]
        simp [q,x,p,rawTopNativeMeshReadSlot432]
      · have hj:t.castSucc≠s.castSucc:=fun e=>ht (Fin.castSucc_injective _ e)
        simp [Fin.snoc_castSucc,Function.update_of_ne ht,Function.update_of_ne hj,p]
  unfold rawTopNativeMeshC3RootedCoefficient432
  simp_rw [hp,hm]
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMeshC3FiniteWard432
