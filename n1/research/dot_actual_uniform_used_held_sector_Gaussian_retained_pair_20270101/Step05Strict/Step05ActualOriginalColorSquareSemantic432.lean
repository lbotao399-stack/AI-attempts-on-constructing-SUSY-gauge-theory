import Step05ActualOriginalScalarTaylorWilson432
import Step05ActualRawTopPhysicalScalarCoefficient432

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopActualColorSquareValue432(F:Fin 3→ℝ→ℝ)(t:ℝ):ℝ:=∑a:Fin 3,F a t*F a t

theorem rawTopActualColorSquareAnalytic432(F:Fin 3→ℝ→ℝ)(hF:∀a,AnalyticAt ℝ (F a) 0):
    AnalyticAt ℝ (rawTopActualColorSquareValue432 F) 0:=by
  unfold rawTopActualColorSquareValue432
  exact Finset.analyticAt_fun_sum _ (fun a _=>(hF a).mul (hF a))

theorem rawTopActualColorSquareTaylor432(F:Fin 3→ℝ→ℝ)(hF:∀a,AnalyticAt ℝ (F a) 0)(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopActualColorSquareValue432 F) k=
      rawTopPhysicalColorSquareCoeff432 (fun l a=>rawTopNormalizedTaylor432 (F a) l) k:=by
  unfold rawTopActualColorSquareValue432 rawTopPhysicalColorSquareCoeff432
  change rawTopNormalizedTaylor432 (fun t=>∑a:Fin 3,(F a*F a) t) k=_
  rw [rawTopNormalizedTaylorSum432 (fun a=>F a*F a) k (fun a=>((hF a).mul (hF a)).contDiffAt)]
  apply Finset.sum_congr rfl
  intro a ha
  exact rawTopNormalizedTaylorProduct432 _ _ k (hF a).contDiffAt (hF a).contDiffAt

theorem rawTopActualWilsonHalfTaylor432(s:ℝ→ℝ)(F:Fin 3→ℝ→ℝ)(hs:AnalyticAt ℝ s 0)
    (hF:∀a,AnalyticAt ℝ (F a) 0)
    (hrel:∀t,rawTopActualColorSquareValue432 F t=s t-s t^2/4)
    (h0:rawTopNormalizedTaylor432 s 0=0)(h1:rawTopNormalizedTaylor432 s 1=0)(k:ℕ)(hk:k≤4):
    rawTopNormalizedTaylor432 (fun t=>s t/2) k=
      rawTopPhysicalWilsonHalfCoeff432 (fun l a=>rawTopNormalizedTaylor432 (F a) l) k:=by
  let q:=rawTopActualColorSquareValue432 F
  have hq:=rawTopActualColorSquareAnalytic432 F hF
  rw [rawTopTaylorWilsonHalf432 s q hs hq hrel h0 h1 k hk,
      rawTopNormalizedTaylorProduct432 q q k hq.contDiffAt hq.contDiffAt]
  unfold rawTopPhysicalWilsonHalfCoeff432 rawTopPhysicalScalarSquareCoeff432
  simp_rw [show ∀l,rawTopNormalizedTaylor432 q l=
      rawTopPhysicalColorSquareCoeff432 (fun l a=>rawTopNormalizedTaylor432 (F a) l) l from
        fun l=>rawTopActualColorSquareTaylor432 F hF l]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualColorSquareAnalytic432
#print axioms Step17Source.Occupied.Marked.rawTopActualColorSquareTaylor432
#print axioms Step17Source.Occupied.Marked.rawTopActualWilsonHalfTaylor432
