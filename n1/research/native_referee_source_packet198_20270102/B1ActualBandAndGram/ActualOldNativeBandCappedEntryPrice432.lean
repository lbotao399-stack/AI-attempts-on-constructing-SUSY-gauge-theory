import ActualOldNativeGroupedBandPaths432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
theorem actualOldNativeCutReadPhaseNorm432(cut:NativeSite n)(ls:List (Link n)):
    ‖actualOldNativeCutReadPhase432 cut ls‖=1:=by
  induction ls with
  | nil=>simp [actualOldNativeCutReadPhase432]
  | cons e es ih=>
    change ‖(if toNativeSite e.1 e.2=cut e.2 then (-1:ℂ) else 1)*
      actualOldNativeCutReadPhase432 cut es‖=1
    rw [norm_mul,ih,mul_one]
    split <;> simp

theorem actualOldNativeBandHSsqEntry432(A:ActualColorBlock)(c d:Fin 3):
    ‖A c d‖^2≤actualOldNativeBandColorHSsq432 A:=by
  unfold actualOldNativeBandColorHSsq432
  calc
    ‖A c d‖^2 ≤ ∑b:Fin 3,‖A c b‖^2 :=
      Finset.single_le_sum (fun b (_:b∈(Finset.univ:Finset (Fin 3)))=>sq_nonneg ‖A c b‖)
        (Finset.mem_univ d)
    _ ≤ ∑a:Fin 3,∑b:Fin 3,‖A a b‖^2 :=
      Finset.single_le_sum (fun a (_:a∈(Finset.univ:Finset (Fin 3)))=>
        Finset.sum_nonneg (fun b _=>sq_nonneg ‖A a b‖)) (Finset.mem_univ c)

theorem actualOldNativeBandCappedEntryPrice432(U:Config n)(x:Site n)(η K:ℝ)
    (p:ActualOldNativeTwoBandPaths432)(c d:Fin 3)(hη:0<η)(hK:0<K):
    ‖actualOldNativeBandCappedDifference432 U x η K p c d‖≤
      2*(K*η*(1+(actualOldNativeBandJoinedRoute432 p).length)^2):=by
  let A:=actualOldNativeBandColorDifference432 U x p
  let z:ℝ:=K*η*(1+(actualOldNativeBandJoinedRoute432 p).length)^2
  have hz:0<z:=by dsimp [z];positivity
  have hscale:actualOldNativeBandDifferenceScale432 η K p=z^2:=rfl
  let r:=actualOldNativeBandColorHSsq432 A/z^2
  have hcap0:0≤Real.smoothTransition ((4-r)/3):=Real.smoothTransition.nonneg _
  have hcap1:Real.smoothTransition ((4-r)/3)≤1:=Real.smoothTransition.le_one _
  change ‖(actualOldNativeBareBlockProfile432
    (actualOldNativeBandColorHSsq432 A/actualOldNativeBandDifferenceScale432 η K p):ℂ)*A c d‖≤2*z
  rw [hscale]
  change ‖(Real.smoothTransition ((4-r)/3):ℂ)*A c d‖≤2*z
  by_cases hr:r≥4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),Complex.ofReal_zero,zero_mul,norm_zero]
    positivity
  · have hsq:actualOldNativeBandColorHSsq432 A < 4*z^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hz)).mp (lt_of_not_ge hr)
    have he:=actualOldNativeBandHSsqEntry432 A c d
    have hab:‖A c d‖≤2*z:=by
      by_contra hn
      have hv:2*z<‖A c d‖:=lt_of_not_ge hn
      have hs:0<(‖A c d‖-2*z)*(‖A c d‖+2*z):=mul_pos (by linarith) (by positivity)
      nlinarith
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcap0]
    exact (mul_le_mul_of_nonneg_right hcap1 (norm_nonneg _)).trans (by simpa using hab)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutReadPhaseNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandCappedEntryPrice432
