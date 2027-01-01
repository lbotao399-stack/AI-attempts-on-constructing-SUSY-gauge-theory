import ActualOldHistoryDuhamelBorelCoefficients432

/-! Literal ordered physical Duhamel simplex of actual selected
ad monomials. Fixed label degrees determine the suffix factors
exactly, so parameter integration introduces no ordinary
contour/Borel uncertainty for this finite chosen word. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Z:Type}[MeasurableSpace Z]

def actualOldDuhamelMonomialSimplex432 (ks:List (ℕ×ℂ)) (T:ℝ):ℂ:=
  (((ks.map Prod.snd).prod:ℂ)*(T:ℂ)^((ks.map Prod.fst).sum+ks.length))/
    (actualOldDuhamelDegreeDenominator432 (ks.map Prod.fst):ℂ)

theorem actualOldDuhamelDegreeDenominator_pos432(ks:List ℕ):
    0<actualOldDuhamelDegreeDenominator432 ks:=by
  have hh:=actualOldDuhamelDegreeDenominator_factorial432 ks
  exact (Nat.factorial_pos _).trans_le hh

theorem actualOldDuhamelMonomialSimplex_eq432
    (ks:List (ℕ×ℂ))(T:ℝ):
    actualRotationSimplex (ks.map(fun kc t=>kc.2*(t:ℂ)^kc.1)) T=
      actualOldDuhamelMonomialSimplex432 ks T:=by
  induction ks generalizing T with
  | nil=>simp [actualRotationSimplex,actualOldDuhamelMonomialSimplex432,
      actualOldDuhamelDegreeDenominator432]
  | cons kc ks ih=>
    have hden:(actualOldDuhamelDegreeDenominator432 (ks.map Prod.fst):ℂ)≠0:=by
      exact_mod_cast (actualOldDuhamelDegreeDenominator_pos432 (ks.map Prod.fst)).ne'
    simp only [List.map_cons,actualRotationSimplex]
    simp_rw [ih,actualOldDuhamelMonomialSimplex432]
    let m:=kc.1+(ks.map Prod.fst).sum+ks.length
    let c:=kc.2*(ks.map Prod.snd).prod/(actualOldDuhamelDegreeDenominator432 (ks.map Prod.fst):ℂ)
    have hfun:∀t:ℝ,kc.2*(t:ℂ)^kc.1*
        ((ks.map Prod.snd).prod*(t:ℂ)^((ks.map Prod.fst).sum+ks.length)/
          (actualOldDuhamelDegreeDenominator432 (ks.map Prod.fst):ℂ))=c*(t:ℂ)^m:=by
      intro t
      dsimp [m,c]
      simp only [pow_add]
      ring
    simp_rw [hfun,intervalIntegral.integral_const_mul]
    have hI:(∫t in (0:ℝ)..T,(t:ℂ)^m)=
      (T:ℂ)^(m+1)/(m+1:ℕ):=by
      norm_cast
      simpa using intervalIntegral.integral_pow (a:=0) (b:=T) m
    rw [hI]
    simp [actualOldDuhamelMonomialSimplex432,actualOldDuhamelDegreeDenominator432,m,c,
      List.map_cons,pow_add]
    field_simp [hden]
    ring

/-- Each list element is its actual original fixed degree,
and its actual measured value at time1. Order preserved. -/
theorem actualOldDuhamelMonomialSimplex_measurable432
    (n:ℕ)(k:Fin n→ℕ)(c:Fin n→Z→ℂ)(hc:∀i,Measurable(c i)):
    Measurable(fun z=>actualRotationSimplex
      (List.ofFn(fun i:Fin n=>fun t=>c i z*(t:ℂ)^k i)) 1):=by
  have hmap:∀z:Z,(List.ofFn(fun i:Fin n=>fun t=>c i z*(t:ℂ)^k i))=
      (List.ofFn(fun i:Fin n=>(k i,c i z))).map(fun kc t=>kc.2*(t:ℂ)^kc.1):=by
    intro z
    simp [List.map_ofFn]
  have hks:∀z:Z,(List.ofFn(fun i:Fin n=>(k i,c i z))).map Prod.fst=List.ofFn k:=by
    intro z
    simp [List.map_ofFn]
  simp_rw [hmap,actualOldDuhamelMonomialSimplex_eq432,actualOldDuhamelMonomialSimplex432,hks]
  simp only [List.map_ofFn,List.prod_ofFn,one_pow,mul_one]
  exact (Finset.measurable_prod _ (fun i _=>hc i)).div_const _

end
end Step17Source.Occupied.Marked
