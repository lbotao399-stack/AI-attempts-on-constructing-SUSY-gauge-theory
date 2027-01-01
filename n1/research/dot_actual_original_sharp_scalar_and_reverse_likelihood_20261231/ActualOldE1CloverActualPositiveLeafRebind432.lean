import ActualOldFirstPhysicalRawCommonPrice432

/-! Literal native four clover leaves as conjugates of true
stored plaquettes, with orientation swap at unsorted planes.
This is the precise protected face roster; no inferred pass
from only a plaquette based at x. True compact all-real
bound from the actual group product. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldCloverLeafBase432(x:Site n)(ρ σ:Fin 4):Fin 4→Site n:=
  ![x,retreat x ρ,retreat (retreat x ρ) σ,retreat x σ]

def actualOldCloverLeafPrefix432(U:Config n)(x:Site n)(ρ σ:Fin 4):Fin 4→SU2:=
  ![1,U (retreat x ρ,ρ),
    U (retreat (retreat x ρ) σ,ρ)*
      U (advance (retreat (retreat x ρ) σ) ρ,σ),
    U (retreat x σ,σ)]

theorem actualOldAdvanceCommute432(x:Site n)(ρ σ:Fin 4):
    advance (advance x ρ) σ=advance (advance x σ) ρ:=by
  fin_cases ρ <;> fin_cases σ <;> simp [advance,add_assoc,add_comm,add_left_comm]

theorem actualOldRetreatCommute432(x:Site n)(ρ σ:Fin 4):
    retreat (retreat x ρ) σ=retreat (retreat x σ) ρ:=by
  fin_cases ρ <;> fin_cases σ <;> simp [retreat,sub_sub,add_comm]

theorem actualOldAdvanceRetreatCommute432(x:Site n)(ρ σ:Fin 4):
    advance (retreat x ρ) σ=retreat (advance x σ) ρ:=by
  fin_cases ρ <;> fin_cases σ <;> simp [advance,retreat,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

/-- All four literal clover loops retain their actual
physical base/complete prefix. The second, third and fourth
are cyclic rotations of the same oriented square based at
their true predecessor faces. -/
theorem actualOldCloverLeafConjugate432(U:Config n)(x:Site n)(ρ σ p:Fin 4):
    holonomy U x (cloverLeaves ρ σ p)=
      star (fundamental (actualOldCloverLeafPrefix432 U x ρ σ p))*
        plaquette U (actualOldCloverLeafBase432 x ρ σ p) ρ σ*
          fundamental (actualOldCloverLeafPrefix432 U x ρ σ p):=by
  fin_cases p <;>
    simp [cloverLeaves,actualOldCloverLeafBase432,actualOldCloverLeafPrefix432,
      holonomy,move,edge,plaquette,fund_one,fund_mul,fund_inv,
      actualOldRetreatAdvance432,actualOldAdvanceRetreat432,actualOldAdvanceCommute432,
      actualOldRetreatCommute432,actualOldAdvanceRetreatCommute432,
      star_mul,mul_assoc,fund_unitaryL,fund_unitaryR]

theorem actualOldPlaquetteOrientationSwap432(U:Config n)(x:Site n)(ρ σ:Fin 4):
    plaquette U x ρ σ=star (plaquette U x σ ρ):=by
  unfold plaquette
  simp [star_mul,mul_assoc]

theorem actualOldPlaquetteSameAxisOne432(U:Config n)(x:Site n)(ρ:Fin 4):
    plaquette U x ρ ρ=1:=by
  unfold plaquette
  rw [mul_assoc,fund_unitaryR,mul_one,fund_unitaryR]

/-- Any actual clover leaf on genuine local tested sorted
physical positive p has the same chord cap; equal-axis leaf
is identically identity. True prefix group is unitary so
its conjugation doesn't enlarge chord. -/
theorem actualOldCloverLeafChordBound432(U:Config n)(x:Site n)(ρ σ p:Fin 4)
    (τ:ℝ)(hτ:0≤τ)
    (hFace:ρ≠σ→‖plaquette U (actualOldCloverLeafBase432 x ρ σ p)
      (min ρ σ) (max ρ σ)-1‖≤τ):
    ‖holonomy U x (cloverLeaves ρ σ p)-1‖≤τ:=by
  let B:=fundamental (actualOldCloverLeafPrefix432 U x ρ σ p)
  let A:=plaquette U (actualOldCloverLeafBase432 x ρ σ p) ρ σ
  rw [actualOldCloverLeafConjugate432]
  have hB:‖B‖=1:=unitary_norm _ (fund_unitaryL _)
  have hA:‖A-1‖≤τ:=by
    rcases lt_trichotomy ρ σ with h|h|h
    · simpa [A,min_eq_left h.le,max_eq_right h.le] using hFace h.ne
    · subst σ
      simp [A,actualOldPlaquetteSameAxisOne432,hτ]
    · rw [show A=star (plaquette U (actualOldCloverLeafBase432 x ρ σ p) σ ρ) from
        actualOldPlaquetteOrientationSwap432 U _ ρ σ,←star_one,←star_sub,norm_star]
      simpa [min_eq_right h.le,max_eq_left h.le] using hFace h.ne.symm
  change ‖star B*A*B-1‖≤τ
  rw [show star B*A*B-1=star B*(A-1)*B by
    rw [mul_sub,Matrix.sub_mul,Matrix.mul_one,fund_unitaryL];ring]
  refine (norm_mul_le _ _).trans ?_
  rw [hB,mul_one]
  exact (norm_mul_le _ _).trans (by rw [norm_star,hB,one_mul];exact hA)

/-- Exact true complete local positive plaquette chart
receipt for E1's four-leaf test. Every actual sorted lower
base/plane must be untouched by original flags. The true t0
can be no larger than outer physical normalization t. -/
theorem actualOldCloverLeafUntouchedBound432(U:Config n)(x:Site n)(t0 t:ℝ)
    (ht:0≤t)(hT:t0≤t)
    (hGood:∀ρ σ p:Fin 4,ρ≠σ→
      ¬actualOldStartupTouched432 (actualOldStartupFlags432 t0 U)
        (actualOldCloverLeafBase432 x ρ σ p,min ρ σ,max ρ σ)):
    ∀ρ σ p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t:=by
  intro ρ σ p
  apply actualOldCloverLeafChordBound432 U x ρ σ p t ht
  intro h
  have hp:min ρ σ<max ρ σ:=min_lt_max.mpr h
  exact (actualOldUntouchedPlaquetteNorm432 t0 U
    (actualOldCloverLeafBase432 x ρ σ p,min ρ σ,max ρ σ) hp
      (hGood ρ σ p h)).trans hT

/-- Same actual compact clover leaf all-real cap, for
exceptional role with true owner and original seed factor. -/
theorem actualOldCloverLeafGlobalBound432(U:Config n)(x:Site n):
    ∀ρ σ p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤2:=by
  intro ρ σ p
  exact actualOldCloverLeafChordBound432 U x ρ σ p 2 (by norm_num)
    (fun _=>actualOldPlaquetteGlobalChordBound432 U
      (actualOldCloverLeafBase432 x ρ σ p,min ρ σ,max ρ σ))

end
end XuGap.ActualMicroscopicRowsU01
