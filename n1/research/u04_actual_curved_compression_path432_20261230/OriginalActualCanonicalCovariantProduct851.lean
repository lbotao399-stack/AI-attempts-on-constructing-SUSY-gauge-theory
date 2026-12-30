import OriginalActualNativeCanonicalLiftPath851
import OriginalActualNativeGroupedPathPrice851
import Mathlib.Tactic

/-! Original Curvature(3) exact microscopic scalar coefficient pair.
The composed canonical lift is compared with the canonical route of
the SUM displacement, never with the shortest physical torus route.
Intermediate color is summed before the absolute price. -/
namespace XuGap.ActualCanonicalCovariantProduct851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

def actualProductDefect (U:Config n)(x:Site n)(z w:LiftVector)(f g:ℂ)(a b:Fin 3):ℂ:=
  f*g*(actualRouteEntry U x (canonicalRoute z++canonicalRoute w) a b-
    actualRouteEntry U x (canonicalRoute (fun i=>z i+w i)) a b)

theorem actualProductDefectExact (U:Config n)(x:Site n)(z w:LiftVector)(f g:ℂ)(a b:Fin 3):
    actualProductDefect U x z w f g a b=
      (∑k:Fin 3,(f*actualRouteEntry U x (canonicalRoute z) a k)*
        (g*actualRouteEntry U (endSigned x (canonicalRoute z)) (canonicalRoute w) k b))-
      f*g*actualRouteEntry U x (canonicalRoute (fun i=>z i+w i)) a b:=by
  unfold actualProductDefect
  rw [←actualColorComposition, mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

def actualProductReads (x:Site n)(z w:LiftVector):List (Link n):=
  actualRouteReads x (canonicalRoute z++canonicalRoute w)++
    actualRouteReads x (canonicalRoute (fun i=>z i+w i))

theorem actualProductReadDetermines (U V:Config n)(x:Site n)(z w:LiftVector)(f g:ℂ)(a b:Fin 3)
    (h:∀l∈actualProductReads x z w,U l=V l):actualProductDefect U x z w f g a b=actualProductDefect V x z w f g a b:=by
  unfold actualProductDefect
  rw [actualRouteEntryReads U V _ _ _ _ (fun l hl=>h l (List.mem_append_left _ hl)),
    actualRouteEntryReads U V _ _ _ _ (fun l hl=>h l (List.mem_append_right _ hl))]

theorem actualProductDefectPrice (U:Config n)(x:Site n)(z w:LiftVector)(f g:ℂ)(a b:Fin 3)(δ:ℝ)(hδ:0≤δ)
    (hweak:∀x j i,‖plaquette U x j i-1‖≤δ):
    ‖actualProductDefect U x z w f g a b‖≤
      18*δ*‖f‖*‖g‖*((canonicalRoute z).length+(canonicalRoute w).length:ℕ)^2:=by
  have he:=actualSameLiftEntryPrice U x (canonicalRoute z++canonicalRoute w)
    (canonicalRoute (fun i=>z i+w i)) a b δ hδ (actualCanonicalProductSameLift z w) hweak
  have hlen : (canonicalRoute (fun i=>z i+w i)).length≤(canonicalRoute z).length+(canonicalRoute w).length:=by
    rw [canonicalRoute_length,canonicalRoute_length,canonicalRoute_length,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _=>Int.natAbs_add_le (z i) (w i))
  have hL : (canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (fun i=>z i+w i)).length≤
      3*((canonicalRoute z).length+(canonicalRoute w).length):=by rw [List.length_append]; omega
  let m:= (canonicalRoute z++canonicalRoute w).length+2*(canonicalRoute (fun i=>z i+w i)).length
  let M:= (canonicalRoute z).length+(canonicalRoute w).length
  have hm:(m:ℝ)≤3*(M:ℝ):=by exact_mod_cast hL
  have hp:((m:ℝ))^2≤(3*(M:ℝ))^2:=pow_le_pow_left₀ (by positivity) hm 2
  have hle : 2*(m:ℝ)^2*δ≤18*δ*(M:ℝ)^2:=by
    calc
      _=2*((m:ℝ)^2*δ):=by ring
      _≤2*((3*(M:ℝ))^2*δ):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hδ) (by norm_num)
      _=_:=by ring
  unfold actualProductDefect
  rw [norm_mul,norm_mul]
  have h:=mul_le_mul_of_nonneg_left (he.trans hle) (mul_nonneg (norm_nonneg f) (norm_nonneg g))
  exact h.trans_eq (by dsimp [M]; ring)

end
end XuGap.ActualCanonicalCovariantProduct851
#print axioms XuGap.ActualCanonicalCovariantProduct851.actualProductDefectExact
#print axioms XuGap.ActualCanonicalCovariantProduct851.actualProductReadDetermines
#print axioms XuGap.ActualCanonicalCovariantProduct851.actualProductDefectPrice
