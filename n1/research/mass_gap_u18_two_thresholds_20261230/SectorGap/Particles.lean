import SectorGap.NoGauss
import SectorGap.Pure
import PuBlend

/-!
# Purity on the compact polynomial algebra and a detected odd state

Extremality uses positivity on every polynomial square, including
nontranslation-invariant competitors. A compact smear of the first
descendant creates a nonzero vector on which the other charge acts.
No particle pole or uniform mass across different vacua is asserted.
-/

noncomputable section

open scoped InnerProductSpace
open GoT MeasureTheory Set

namespace SectorGap

variable {T : Theory} {m : ℝ}

/-- The weak commutant result of IrScalar and the dominated-state theorem
of DmEquiv meet on exactly the same smooth domain. -/
theorem extreme (h : SYM T) : SectorPurity.Extreme T ∧ SectorPurity.Parts T := by
  have seed : MixedVacuum.Seed T :=
    ⟨h.spectrum,h.vacuum_trans,h.field_star,h.field_trans,LocalCore.total_of_sym h⟩
  have k := SectorPurity.scalar_parts seed h.vacuum_norm (fun _ b => Pure.weak_scalar h b)
  exact ⟨SectorPurity.parts_extreme h.vacuum_norm k,k⟩

/-- This vector is created by an odd field in the same theory. The
bottom edge of its energy measure is above the closed vacuum cut. -/
def OddExcitation (T : Theory) (m : ℝ) : Prop :=
  ∃ (f : Test) (v : T.U.smooth), HasCompactSupport f ∧
    v = T.field (T.lam 1) f T.Ω ∧ v = T.Q 1 (T.field T.φ f T.Ω) ∧
    T.Q 0 v ≠ 0 ∧ v ≠ 0 ∧ T.U.lor (-1) (v : T.H) = -(v : T.H) ∧
    ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ = 0 ∧
    0 < m * ‖(v : T.H)‖ ^ 2 ∧
    m * ‖(v : T.H)‖ ^ 2 ≤ (⟪(v : T.H),(T.U.P 0 v : T.H)⟫_ℂ).re ∧
    ∀ K : T.U.Calculus, K.μ v {p | p 0 ∈ Icc (0 : ℝ) m} = 0

theorem excitation (h : SYM T) (gap : PhysicalGap T m) : OddExcitation T m := by
  obtain ⟨f,k,n⟩ := detects h
  let v := T.field (T.lam 1) f T.Ω
  have ne : v ≠ 0 := fun a => n (by change T.Q 0 v = 0; rw [a,map_zero])
  have charged : v = T.Q 1 (T.field T.φ f T.Ω) := by
    unfold v Theory.lam
    rw [← (h.variation 1 T.φ f).1,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,(h.charge_vacuum 1).1,map_zero,sub_zero]
  have orth : ⟪(T.Ω : T.H),(v : T.H)⟫_ℂ = 0 := by
    rw [charged,Move.star_charge h,(h.charge_vacuum 1).2,Submodule.coe_zero,
      inner_zero_left,neg_zero]
  refine ⟨f,v,k,rfl,charged,n,ne,?_,orth,mul_pos gap.positive
    (pow_pos (norm_pos_iff.mpr fun k => ne (Subtype.ext k)) _),gap.form _ orth,?_⟩
  · have fixed : lo T (-1) T.Ω = T.Ω := Subtype.ext (h.vacuum_lor _)
    have odd : T.par (T.lam 1) = -T.lam 1 := by
      rw [Theory.lam,par_δ h,show T.par T.φ = T.φ from (h.φ_scalar _).1]
    have flip : lo T (-1) v = -v := by
      change (lo T (-1) * T.field (T.lam 1) f) T.Ω = _
      rw [par_field h,Module.End.mul_apply,odd,fixed,map_neg,LinearMap.neg_apply,
        LinearMap.neg_apply]
    exact congrArg Subtype.val flip
  intro K
  let s : Set E4 := {p | p 0 ∈ Icc (0 : ℝ) m}
  have ms : MeasurableSet s :=
    measurableSet_Icc.preimage (show Measurable fun p : E4 => p 0 by fun_prop)
  have b : BddSymbol (s.indicator (1 : E4 → ℂ)) := by
    refine ⟨measurable_one.indicator ms,1,fun p => ?_⟩
    by_cases hp : p ∈ s <;> simp [hp]
  have cut : K.read (s.indicator (1 : E4 → ℂ)) (v : T.H) = 0 := by
    rw [gap.read K ⟨gap.positive.le,le_rfl⟩,orth,zero_smul]
  let c : T.U.BorelCalculus := ⟨K.read,K.μ,K.finite,K.support,K.one,K.add,K.smul,K.mul,
    K.star,K.bound,K.measure,K.square,K.trans⟩
  have z := (CalculusLaws.read_eq_zero c b (v : T.H)).mp cut
  rw [ae_iff] at z
  exact measure_mono_null (fun p hp => show s.indicator (1 : E4 → ℂ) p ≠ 0 by
    rw [Set.indicator_of_mem (show p ∈ s from hp)]; exact one_ne_zero) z

end SectorGap

#print axioms SectorGap.extreme
#print axioms SectorGap.excitation
