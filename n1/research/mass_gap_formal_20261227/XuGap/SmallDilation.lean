import XuGap.SmallVacuum
import XuGap.TimeFrequency

/-!
# The physical test after changing units, with both time signs
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def fifthTest (f : TimeTest) (E : LiftEnergy) : TimeTest :=
  (E.val^5)⁻¹ • timeDilate f E.val

theorem shortSupport.fifth {r : ℝ} {f : TimeTest} (h : shortSupport r f)
    (E : LiftEnergy) : shortSupport (r/E.val) (fifthTest f E) := by
  intro t ht
  have e := E.property.1
  change (E.val^5)⁻¹ • timeDilate f E.val t = 0
  rw [timeDilate_apply f e,h _ (by rw [abs_mul,abs_of_pos e,mul_comm]; exact (div_lt_iff₀ e).mp ht),smul_zero,smul_zero]

theorem shortSupport.fifth_star {r : ℝ} {f : TimeTest} (h : shortSupport r f)
    (E : LiftEnergy) : (h.fifth E).dagger = fifthTest h.dagger E := by
  ext t
  change conj ((E.val^5)⁻¹ • timeDilate f E.val t) =
    (E.val^5)⁻¹ • timeDilate h.dagger E.val t
  rw [timeDilate_apply f E.property.1,timeDilate_apply _ E.property.1]
  simp only [Complex.real_smul,map_mul,Complex.conj_ofReal]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H}

def physicalColumn (E : LiftEnergy) (p : LiftCuts (P E.val) Ω)
    (D : ℝ → H →L[ℂ] H) (f : TimeTest) :=
  ∑' j, ∫ t, f t • p.block (fun k => D ((1+(k:ℝ))*E.val)) j (E.val*t)

theorem physicalColumn_eq (E : LiftEnergy) (p : LiftCuts (P E.val) Ω)
    (D : ℝ → H →L[ℂ] H) (f : TimeTest) :
    physicalColumn E p D (fifthTest f E) = p.full (scaledField D E) f := by
  apply tsum_congr
  intro j
  rw [← time_change_scale (fun t => f t • p.block (scaledField D E) j t) E.property.1]
  apply integral_congr_ae
  filter_upwards with t
  change ((E.val^5)⁻¹ • timeDilate f E.val t) • _ = _
  rw [timeDilate_apply f E.property.1,smul_assoc,smul_assoc]
  simp only [LiftCuts.block,scaledField,mul_smul_comm,smul_mul_assoc]
  rw [smul_comm (f _) (E.val^5)⁻¹,smul_comm E.val (E.val^5)⁻¹]

#print axioms XuGap.shortSupport.fifth
#print axioms XuGap.shortSupport.fifth_star
#print axioms XuGap.physicalColumn_eq

end XuGap
