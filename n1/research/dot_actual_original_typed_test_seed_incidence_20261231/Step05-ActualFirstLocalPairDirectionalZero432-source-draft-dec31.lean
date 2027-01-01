import Step05ActualFirstSelectedGramColorSign432
import Step05ActualFirstWindowLocalPairColorSign432
import Step05ActualFirstPiColorFrameExp432

/-! Actual first determinant physical local 3-color trace has
zero first directional derivative at flat when the same original
selected affine coefficients transform by its actual pi-color
row/column sign action. Source receipt is the physical dF/ell/dQ
covariance on true common protected branch, not an independent
local determinant evenness assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
open Filter Topology
variable {I E R:Type}[Fintype E][DecidableEq E][Fintype R]

def actualFirstLocalPiSign432 (a:Fin 3)(q:E×Fin 3):ℝ:=
  actualFirstPiColorSign432 a q.2

/-- One actual physical localPair, grouped across its three
colors before forming its Mayer. -/
theorem actualFirstLocalPhysicalPairDirectionalZero432
    (w:Windows I (E×Fin 3))(Rows:ℝ→XuGap.Sprint19.Rows (E×Fin 3) R)
    (Aflat:Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (O Oflat:NativeWindowRoster (E×Fin 3))(e:E)(a:Fin 3)
    (sR:R→ℝ)(hR:∀r,sR r*sR r=1)
    (hPos:∀ᶠt:ℝ in 𝓝 0,(fullSelectedGram w (Rows t)).PosDef)
    (hrow:∀ᶠt:ℝ in 𝓝 0,∀r q,
      w.coeff (Rows (-t)) r q=
        sR r*actualFirstLocalPiSign432 a q*w.coeff (Rows t) r q)
    (v:ℝ)
    (hd:HasDerivAt (fun t=>actualFirstPhysicalDeterminantNegativeLog432
      (fullSelectedGram w (Rows t)) Aflat O Oflat (.localPair e)) v 0):
    v=0:=by
  let F:=fun t=>actualFirstPhysicalDeterminantNegativeLog432
      (fullSelectedGram w (Rows t)) Aflat O Oflat (.localPair e)
  have hs:∀q:E×Fin 3,actualFirstLocalPiSign432 a q*actualFirstLocalPiSign432 a q=1:=
    fun q=>actualFirstPiColorSignSq432 a q.2
  have he:F=ᶠ[𝓝 (0:ℝ)] fun t=>F (-t):=by
    filter_upwards [hPos,hrow] with t hp ht
    have hG:fullSelectedGram w (Rows (-t))=
        actualFirstSignConj432 (actualFirstLocalPiSign432 a) (fullSelectedGram w (Rows t)):=by
      ext i j
      rw [actualFirstSelectedGramColorSign432 w (Rows t) (Rows (-t)) sR
        (actualFirstLocalPiSign432 a) hR hs ht]
      unfold actualFirstSignConj432
      ring
    unfold F actualFirstPhysicalDeterminantNegativeLog432
    rw [hG]
    apply Finset.sum_congr rfl
    intro c _
    exact (actualFirstLocalPairColorSign432 (actualFirstLocalPiSign432 a) hs _ Aflat hp
      O Oflat (e,c)).symm
  exact actualFirstEvenLocalDerivativeZero432 F v he hd

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLocalPhysicalPairDirectionalZero432
