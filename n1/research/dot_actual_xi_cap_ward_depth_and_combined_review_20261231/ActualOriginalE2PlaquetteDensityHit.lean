import ActualOriginalCurrentEquationRows
import XuGap.WardDensity
import XuGap.WardAxes
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Literal original one-plaquette density replacement in the
physical field equation. Every factor is on the SAME original
gauge field; at a zero collar we do not divide by that factor.
Actual source mark has one true positive plaquette and the
physical four stored-link dependency, including predecessor
for the backward force. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

abbrev OldPlaquetteIndex (n:ℕ):=Site n×Fin 4×Fin 4

def actualOldPlaquetteRead (p:OldPlaquetteIndex n):Finset (Link n):=
  {(p.1,p.2.1),(advance p.1 p.2.1,p.2.2),
    (advance p.1 p.2.2,p.2.1),(p.1,p.2.2)}

def actualOldPlaquetteFactor (β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  if p.2.1<p.2.2 then (plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2):ℂ) else 1

theorem actualOldGaugeFactorProduct (β:ℝ)(U:Config n):
    gaugeFactor β U=∏p:OldPlaquetteIndex n,actualOldPlaquetteFactor β p U:=by
  simp only [gaugeFactor,gaugeDensity,Fintype.prod_prod_type,Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro μ _
  apply Finset.prod_congr rfl
  intro ν _
  by_cases h:μ<ν <;> simp [actualOldPlaquetteFactor,h]

theorem actualOldPlaquetteFactorAlong (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):
    Along R.flow (actualOldPlaquetteFactor β p) U:=by
  by_cases h:p.2.1<p.2.2
  · simp only [actualOldPlaquetteFactor,if_pos h]
    exact (along_weight β (fun V=>along_plaquette R V p.1 p.2.1 p.2.2) U).toComplex
  · simp only [actualOldPlaquetteFactor,if_neg h]
    exact along_const _

/-- The original four-link plaquette uses no link outside its
literal support. The selected left rotor is fixed at every
other physical link, on the entire orbit. -/
theorem actualOldPlaquetteNoHit (e:Link n)(a:Fin 3)
    (p:OldPlaquetteIndex n)(U:Config n)(t:ℝ)
    (h:e∉actualOldPlaquetteRead p):
    plaquette ((colorRotation e a).flow.move t U) p.1 p.2.1 p.2.2=
      plaquette U p.1 p.2.1 p.2.2:=by
  simp only [actualOldPlaquetteRead,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  have h1:(p.1,p.2.1)≠e:=Ne.symm h.1
  have h2:(advance p.1 p.2.1,p.2.2)≠e:=Ne.symm h.2.1
  have h3:(advance p.1 p.2.2,p.2.1)≠e:=Ne.symm h.2.2.1
  have h4:(p.1,p.2.2)≠e:=Ne.symm h.2.2.2
  simp [plaquette,LinkRotation.flow,colorRotation,singleCurve,Pi.mul_apply,h1,h2,h3,h4]

def actualOldPlaquetteDensityHit (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):ℂ:=
  velocity R.flow (actualOldPlaquetteFactor β p) U *
    ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,
      actualOldPlaquetteFactor β q U

theorem actualOldGaugeFactorDensityHits (R:LinkRotation n)(β:ℝ)(U:Config n):
    velocity R.flow (gaugeFactor β) U=
      ∑p:OldPlaquetteIndex n,actualOldPlaquetteDensityHit R β p U:=by
  have h:=HasDerivAt.finset_prod
    (fun (p:OldPlaquetteIndex n) (_:p∈(Finset.univ:Finset (OldPlaquetteIndex n)))=>
      (actualOldPlaquetteFactorAlong R β p U).at_zero)
  have he := h.deriv
  simp_rw [R.flow.zero] at he
  unfold velocity
  simp_rw [actualOldGaugeFactorProduct]
  rw [he]
  apply Finset.sum_congr rfl
  intro p _
  simp [actualOldPlaquetteDensityHit,smul_eq_mul,mul_comm]

theorem actualOldDensityHitZeroOutside (e:Link n)(a:Fin 3)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n)
    (h:¬(p.2.1<p.2.2 ∧ e∈actualOldPlaquetteRead p)):
    actualOldPlaquetteDensityHit (colorRotation e a) β p U=0:=by
  have he: ∀t:ℝ,actualOldPlaquetteFactor β p ((colorRotation e a).flow.move t U)=
      actualOldPlaquetteFactor β p U:=by
    intro t
    by_cases hp:p.2.1<p.2.2
    · have hn:e∉actualOldPlaquetteRead p:=fun he=>h ⟨hp,he⟩
      simp only [actualOldPlaquetteFactor,if_pos hp,actualOldPlaquetteNoHit e a p U t hn]
    · simp [actualOldPlaquetteFactor,hp]
  have hz:velocity (colorRotation e a).flow (actualOldPlaquetteFactor β p) U=0:=by
    unfold velocity
    have hf:(fun t=>actualOldPlaquetteFactor β p ((colorRotation e a).flow.move t U))=
        (fun _=>actualOldPlaquetteFactor β p U):=funext he
    rw [hf,deriv_const]
  simp [actualOldPlaquetteDensityHit,hz]

def actualOldPhysicalDensityHitRoster (e:Link n):Finset (OldPlaquetteIndex n):=
  Finset.univ.filter fun p=>p.2.1<p.2.2 ∧ e∈actualOldPlaquetteRead p

theorem actualOldGaugeFactorLocalHits (e:Link n)(a:Fin 3)(β:ℝ)(U:Config n):
    velocity (colorRotation e a).flow (gaugeFactor β) U=
      ∑p∈actualOldPhysicalDensityHitRoster e,
        actualOldPlaquetteDensityHit (colorRotation e a) β p U:=by
  rw [actualOldGaugeFactorDensityHits,actualOldPhysicalDensityHitRoster,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rfl
  · rename_i h
    exact actualOldDensityHitZeroOutside e a β p U h

/-- Exact original force (4): one local density factor struck
and all other factors untouched. No relative logarithmic force
required, and no duplicate original gauge weight. -/
theorem actualOldWeightedForceDensityHits (β:ℝ)(U:Config n)(x:Site n)
    (ν:Fin 4)(a:Fin 3):
    originalWeightedForce β U x ν a=
      (2/(β:ℂ))*
        ((-1/2:ℂ) * ∑p∈actualOldPhysicalDensityHitRoster (x,ν),
          actualOldPlaquetteDensityHit (colorRotation (x,ν) a) β p U+
         ∑b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*((-1/2:ℂ)*
           ∑p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν),
              actualOldPlaquetteDensityHit (colorRotation (retreat x ν,ν) b) β p U)):=by
  unfold originalWeightedForce originalSymmetricSiteStrike originalPhysicalStrike
  simp_rw [actualOldGaugeFactorLocalHits]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldWeightedForceDensityHits
