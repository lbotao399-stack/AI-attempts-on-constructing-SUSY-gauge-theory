import HeatColumn

/-!
# Local time averages on the physical domain suffice for the reflected estimate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open Continuum (Chart)
variable {T r R c : ℝ} {V : ℝ → ℝ → H →L[ℂ] H}

def heatField (P : PointFamily m Λ) (q : Charges g P.grade) (p : Bool) (ρ : ℝ)
    (V : ℝ → H →L[ℂ] H) : Prop :=
  ∃ A : Point s, (∀ d : ℝ, 0 < d → V d = A.block d) ∧
    ∀ r R : ℝ, 0 < r → ρ+r < R → ∀ f : TimeTest, shortSupport r f →
      heatAt P q (diamond 0 R) p (lineOperator g q.positive A f 0)

theorem heat_field_compatible (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (h : ∀ t, 0 ≤ t → heatField P q p (c * Real.exp (-t)) (V t)) :
    heatCompatible S V := by
  intro t ht d K hd hk
  obtain ⟨A,e,_⟩ := h t ht
  rw [e d hd,e K (hd.trans_le hk),cut d hd,mul_assoc]
  exact (A.restrict hd hk).symm

theorem heat_smear_local {A : Point s} {ρ : ℝ} (ht : 0 < T) (hr : 0 < r)
    (hρ : ρ+r/T < R) {f : TimeTest} (hf : shortSupport r f)
    (localA : ∀ r R : ℝ, 0 < r → ρ+r < R → ∀ f : TimeTest, shortSupport r f →
      heatAt P q (diamond 0 R) p (lineOperator g q.positive A f 0)) :
    heatAt P q (diamond 0 R) p
      (lineOperator g q.positive (oppositePoint A) (timeDilate f T) 0) := by
  have k : shortSupport (r/T) (timeDilate hf.dagger T) := by
    intro u hu
    have he : r < |T*u| := by
      rw [abs_mul,abs_of_pos ht,mul_comm]
      exact (div_lt_iff₀ ht).mp hu
    rw [timeDilate_apply _ ht]
    change T • conj (f (T*u)) = 0
    rw [hf _ he,map_zero,smul_zero]
  have local' := localA _ _ (div_pos hr ht) hρ _ k
  rw [← heat_line_adjoint g q.positive A ht hf] at local'
  simpa only [Ops.involution] using heatAt_dagger local'

theorem heat_short_physical (loc : P.Local g q.positive hookTests)
    (hg : S.cut 0 s.Ω = (s.Ω:H)) (cut : ∀ d, 0 < d → S.cut d = s.P d)
    (time : heatTime m S)
    (h : ∀ t, 0 ≤ t → heatField P q p (c * Real.exp (-t)) (V t)) :
    heatShort hg (heatRegion (P.build g q.positive hookTests loc)) V (2*c) := by
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨A,e,localA⟩ := h t ht
  intro T _ r hr _ hρ f hf hp
  have hs : c * Real.exp (-t) + r/T < 7*r/4/T := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  have hi : 7*r/4/T < 2*r/T := (div_lt_div_iff_of_pos_right hp).mpr (by linarith)
  have ready := heat_smear_local hp hr hs hf localA
  have hy := heat_right loc ready hi hp.le
  rw [heat_line_adjoint g q.positive A hp hf] at hy
  have e' : heatWord V t T = heatRows (oppositePoint A) T := by
    funext j
    have hj : 0 < (1+(j:ℝ))*T := by positivity
    rw [heatWord,heatRows,e _ hj,opposite_block A hj]
  have e'' : (fun j => star (heatWord V t T j)) = heatRows A T := by
    funext j
    rw [heatWord,star_star,heatRows,e _ (by positivity)]
  dsimp only
  rw [e'',e',heat_column g q.positive _ hg cut time hp,
    heat_column g q.positive _ hg cut time hp,cut T hp]
  change heatApprox _ _ _ _ ((lineOperator g q.positive A (timeDilate hf.dagger T) 0).act
    (s.cut.core hp.le s.Ω):H)
  rw [show s.cut.core hp.le s.Ω = s.Ω from Subtype.ext (s.fix hp.le)]
  exact hy

#print axioms XuGap.EnergyUnits.heat_field_compatible
#print axioms XuGap.EnergyUnits.heat_smear_local
#print axioms XuGap.EnergyUnits.heat_short_physical

end EnergyUnits
end XuGap
