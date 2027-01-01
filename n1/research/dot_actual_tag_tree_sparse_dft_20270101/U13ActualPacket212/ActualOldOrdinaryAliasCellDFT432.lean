import ActualOrdinaryPhysicalAliasOrthogonality432
import ActualOldOrdinaryAliasFineCrossingPhase432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact original centered fine cell alias DFT at complex momentum,
inverse uses inverse phase (not star on the strip). Spin factor is
the same finite Fin4 roster. This is the missing change-of-coordinates
tool, not a fitted principal end. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasPhaseExisting432(L:ℕ)(p:HistMomentum)(l r:HistAlias L):
    actualOldOrdinaryFineAliasPhase432 L p l r=actualAliasPhysicalPhase432 L p l r:=by
  unfold actualOldOrdinaryFineAliasPhase432 actualAliasPhysicalPhase432
  congr 2
  apply Finset.sum_congr rfl;intro i _
  unfold actualHistAliasOffset432
  push_cast
  rfl

def actualOldOrdinaryCellDFT432(L:ℕ)(p:HistMomentum):Matrix (HistAlias L) (HistAlias L) ℂ:=
  fun r l=>actualAliasPhysicalPhase432 L p l r/(L:ℂ)^2

def actualOldOrdinaryCellIDFT432(L:ℕ)(p:HistMomentum):Matrix (HistAlias L) (HistAlias L) ℂ:=
  fun l r=>(actualAliasPhysicalPhase432 L p l r)⁻¹/(L:ℂ)^2

theorem actualOldOrdinaryCellDFTInverse432(L:ℕ)(hL:0<L)(p:HistMomentum):
    actualOldOrdinaryCellIDFT432 L p*actualOldOrdinaryCellDFT432 L p=1 ∧
    actualOldOrdinaryCellDFT432 L p*actualOldOrdinaryCellIDFT432 L p=1:=by
  classical
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have h:actualOldOrdinaryCellIDFT432 L p*actualOldOrdinaryCellDFT432 L p=1:=by
    ext a b
    simp only [Matrix.mul_apply,actualOldOrdinaryCellIDFT432,actualOldOrdinaryCellDFT432,Matrix.one_apply]
    calc
      _=(∑r:HistAlias L,actualAliasPhysicalPhase432 L p b r*
        (actualAliasPhysicalPhase432 L p a r)⁻¹)/(L:ℂ)^4:=by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl;intro r _
        field_simp [hLc] <;> ring
      _=_:=by
        rw [actualAliasPhysicalOrthogonality432 L hL p b a]
        by_cases hab:a=b
        · subst b;simp [hLc]
        · simp [hab,Ne.symm hab]
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩

abbrev ActualOldOrdinarySpinCellDFTIndex432(L:ℕ):=HistAlias L×Fin 4

def actualOldOrdinarySpinCellDFT432(L:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinarySpinCellDFTIndex432 L) (ActualOldOrdinarySpinCellDFTIndex432 L) ℂ:=
  fun r l=>if r.2=l.2 then actualOldOrdinaryCellDFT432 L p r.1 l.1 else 0

def actualOldOrdinarySpinCellIDFT432(L:ℕ)(p:HistMomentum):
    Matrix (ActualOldOrdinarySpinCellDFTIndex432 L) (ActualOldOrdinarySpinCellDFTIndex432 L) ℂ:=
  fun l r=>if l.2=r.2 then actualOldOrdinaryCellIDFT432 L p l.1 r.1 else 0

theorem actualOldOrdinarySpinCellDFTInverse432(L:ℕ)(hL:0<L)(p:HistMomentum):
    actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinarySpinCellDFT432 L p=1 ∧
    actualOldOrdinarySpinCellDFT432 L p*actualOldOrdinarySpinCellIDFT432 L p=1:=by
  classical
  have h:actualOldOrdinarySpinCellIDFT432 L p*actualOldOrdinarySpinCellDFT432 L p=1:=by
    ext a b
    simp only [Matrix.mul_apply,actualOldOrdinarySpinCellIDFT432,actualOldOrdinarySpinCellDFT432,
      Matrix.one_apply,Fintype.sum_prod_type]
    by_cases hs:a.2=b.2
    · have he:∀r:HistAlias L, (∑s:Fin 4,(if a.2=s then actualOldOrdinaryCellIDFT432 L p a.1 r else 0)*
          (if s=b.2 then actualOldOrdinaryCellDFT432 L p r b.1 else 0))=
          actualOldOrdinaryCellIDFT432 L p a.1 r*actualOldOrdinaryCellDFT432 L p r b.1:=by
        intro r
        rw [Finset.sum_eq_single a.2]
        · simp [hs]
        · intro s _ h;simp [Ne.symm h]
        · simp
      simp_rw [he]
      have h0:=congrFun (congrFun (actualOldOrdinaryCellDFTInverse432 L hL p).1 a.1) b.1
      change (∑r:HistAlias L,actualOldOrdinaryCellIDFT432 L p a.1 r*
        actualOldOrdinaryCellDFT432 L p r b.1)=(if a.1=b.1 then 1 else 0) at h0
      rw [h0]
      simp [Prod.ext_iff,hs]
    · have he:∀r:HistAlias L, (∑s:Fin 4,(if a.2=s then actualOldOrdinaryCellIDFT432 L p a.1 r else 0)*
          (if s=b.2 then actualOldOrdinaryCellDFT432 L p r b.1 else 0))=0:=by
        intro r;apply Finset.sum_eq_zero;intro s _
        by_cases h:a.2=s
        · simp [h,show s≠b.2 from fun h' => hs (h.trans h')]
        · simp [h] 
      simp_rw [he]
      simp [Prod.ext_iff,hs]
  exact ⟨h,Matrix.mul_eq_one_comm.mp h⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasPhaseExisting432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryCellDFTInverse432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinCellDFTInverse432
