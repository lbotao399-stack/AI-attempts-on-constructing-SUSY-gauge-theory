import FarWords

/-!
# Vacuum exclusion with only Hilbert cyclicity

With a band vector on the bra, the adjoint column is uniformly
bounded over all translations. Approximate only the ket. The
constant may depend on the operator and on the band.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {A : Ops D} (g : Generators m)

omit [CompleteSpace H] in
theorem adjoint_pair (B : Ops D) (v w : D) :
    ⟪B.dagger.act v,w⟫_ℂ = ⟪v,B.act w⟫_ℂ := by
  rw [B.dagger.pair,B.involution]

theorem column_shift_bound (m : Motion s) (he : 0 < e) (x : Spacetime) (B : Ops D) (u : H) :
    ‖s.right he.le (shifted m x B) u‖ ≤ ‖s.right he.le B‖ * ‖u‖ := by
  have h : s.right he.le (shifted m x B) u =
      m.U (-x) (s.right he.le B ((m.tr e).R x u)) := by
    change m.U (-x) (B.act (m.move x (s.cut.core he.le u))) =
      m.U (-x) (B.act (s.cut.core he.le ((m.tr e).R x u)))
    rw [show s.cut.core he.le ((m.tr e).R x u) = m.move x (s.cut.core he.le u)
      from Subtype.ext (m.right _ he x u)]
  rw [h,m.unit_norm]
  exact ((s.right he.le B).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa using ((m.tr e).R x).le_of_opNorm_le ((m.tr e).normR x) u) (norm_nonneg _))

include g in
theorem remote_read {W : Ops D} (hz : ⟪s.Ω,A.act s.Ω⟫_ℂ = 0) (hw : remote m A W)
    (he : 0 < e) (u : H) :
    ExcludesConstant (fun x => ⟪s.right he.le
      (shifted m (coordinates x) A).dagger u,(W.act s.Ω : H)⟫_ℂ) := by
  intro z M hm
  apply (vacuumMotion g).far_constant (v := (A.act s.Ω:H))
    (w := (W.dagger.act (s.cut.core he.le u):H)) hz spaceRay
  intro x
  filter_upwards [hw x] with j hj
  let y := coordinates (spaceRay j+x)
  have eq : (shifted m y A).act (W.act s.Ω) = W.act ((shifted m y A).act s.Ω) :=
    congrArg (fun B : Ops D => B.act s.Ω) hj.eq
  change ‖⟪(W.dagger.act (s.cut.core he.le u):H),m.U (-y) (A.act s.Ω)⟫_ℂ-z‖ ≤ M
  rw [← vac_shift g]
  change ‖⟪W.dagger.act (s.cut.core he.le u),(shifted m y A).act s.Ω⟫_ℂ-z‖ ≤ M
  rw [adjoint_pair,← eq,← adjoint_pair]
  exact hm _

include g in
theorem excludes_cut (cyclic : F.HilbertCyclic) (h : A ∈ centeredWords F)
    (he : 0 < e) (u v : H) :
    ExcludesConstant (fun x => ⟪u,(m.tr e).orbit (cutAt s e A) (coordinates x) v⟫_ℂ) := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp (cyclic (s.P e v))
  let Y := fun x => s.right he.le (shifted m (coordinates x) A).dagger u
  have h₀ (j) : ExcludesConstant (fun x => ⟪Y x,a j⟫_ℂ) := by
    obtain ⟨W,hw,hv⟩ := preparation (ha j) h
    rw [← hv]
    exact remote_read g h.1 hw he u
  refine ExcludesConstant.limit h₀
    (δ := fun j => ‖s.right he.le A.dagger‖ * ‖u‖ * ‖a j - s.P e v‖)
    (by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (‖s.right he.le A.dagger‖ * ‖u‖)) ?_
  intro j x
  have hv : ⟪u,(m.tr e).orbit (cutAt s e A) (coordinates x) v⟫_ℂ = ⟪Y x,s.P e v⟫_ℂ := by
    rw [← cut_shift m he,cutAt,dif_pos he]
    let B := shifted m (coordinates x) A
    change ⟪u,s.P e (s.right he.le B v)⟫_ℂ = _
    rw [← s.cut.hermitian e he.le]
    exact (adjoint_pair B (s.cut.core he.le u) (s.cut.core he.le v)).symm
  rw [hv,← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (by unfold Y; rw [shifted_dagger]; exact column_shift_bound m he _ _ _) (norm_nonneg _))

#print axioms XuGap.EnergyUnits.adjoint_pair
#print axioms XuGap.EnergyUnits.column_shift_bound
#print axioms XuGap.EnergyUnits.remote_read
#print axioms XuGap.EnergyUnits.excludes_cut
end EnergyUnits
end XuGap
