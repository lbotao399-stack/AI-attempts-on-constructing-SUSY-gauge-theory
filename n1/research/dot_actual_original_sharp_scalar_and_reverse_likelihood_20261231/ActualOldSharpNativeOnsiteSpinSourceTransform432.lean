import ActualOldSharpNativeCurrentSpinSiteBlock432

/-! Exact native physical per-row right action for an onsite
spin/color curvature row, under a pure spin-site generator.
The output spin combination is the actual R†, no independent
source coefficient or fitted reading map. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldOnsiteSpinRow432(x:Site n)(α:Fin 4)
    (C:Fin 3→Matrix (Fin 4) (Fin 4) ℂ):Slot n→ℂ:=
  fun i=>if i.1=x then C i.2.2 α i.2.1 else 0

theorem actualOldOnsiteSpinTraceRead432(U:Config n)(x:Site n)(α:Fin 4):
    curvatureTraceRow U x α=actualOldOnsiteSpinRow432 x α (curvatureSpin U x):=rfl

theorem actualOldOnsiteSpinCurrentRead432(U:Config n)(x:Site n)(μ α:Fin 4):
    supercurrentRow U x μ α=actualOldOnsiteSpinRow432 x α
      (fun a=>curvatureSpin U x a*gammaSpin μ):=rfl

theorem actualOldOnsiteSpinSourceTransform432(g:Symmetry n)
    (p:Equiv.Perm (Site n))(R:Matrix (Fin 4) (Fin 4) ℂ)
    (hV:∀(x y:Site n)(l k:Fin 4)(a b:Fin 3),g.basis.V (x,l,a) (y,k,b)=
      if y=p x∧a=b then R l k else 0)
    (x:Site n)(α:Fin 4)(A B:Fin 3→Matrix (Fin 4) (Fin 4) ℂ)
    (hu:star R*R=1)(hv:R*star R=1)(hA:∀a,R*A a=B a*R):
    actualOldSourceRowsMove432 g (fun _ :Fin 1=>actualOldOnsiteSpinRow432 (p x) α A) 0=
      actualOldOnsiteSpinRow432 x α (fun a=>star R*B a):=by
  classical
  have hB(a:Fin 3):A a*star R=star R*B a:=by
    have e:=congrArg (fun X=>star R*X*star R) (hA a)
    simpa [Matrix.mul_assoc,←Matrix.mul_assoc (star R) R,hu,hv] using e
  funext i
  rcases i with ⟨y,l,a⟩
  unfold actualOldSourceRowsMove432 ActualOldOrderedWordMixed432.sourceRightMul432
  simp only [orderedMatrix,Equiv.symm_apply_apply]
  rw [Equiv.sum_comp (slotOrder n).symm]
  simp only [Fintype.sum_prod_type,Matrix.star_apply,hV,actualOldOnsiteSpinRow432]
  by_cases h:y=x
  · subst y
    simp [Matrix.mul_apply,star_ite,star_zero,Finset.sum_ite_eq',hB]
  · have hp:p y≠p x:=p.injective.ne h
    simp [h,hp]

end
end XuGap
