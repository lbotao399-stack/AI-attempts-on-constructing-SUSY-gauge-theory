import ChargeLimit.OneFieldSilent
import ChargeLimit.TranslationFit

/-! A homogeneous solution is invisible in every equation, including the clock and both Gram terms. The base point need not satisfy any law. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Realization
variable (V : Kinematics T) (x d : Fit)

def Null (V : Kinematics T) (B : TestFamily) (d : Fit) :=
  ∀ q : Clause B × T.domain, formula V q (d 0) (d 1) (d 2) 0 = 0

lemma Null.zero (h : Null V B d) :
    ∀ q : EnergyIndex B, comparison (vacuumNumber V) q (d 0) (d 1) (d 2) 0 = 0 :=
  fun q => h (some (.inr q),0)

lemma comparison_shift (h : Null V B d) (r : ℂ) (q : EnergyIndex B) :
    comparison (vacuumNumber V) q ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) 1 =
      comparison (vacuumNumber V) q (x 0) (x 1) (x 2) 1 := by
  rcases q with ⟨n,f,b,i,j⟩
  have L (a : Fin 2) : evaluation V (actL ((x+r•d) 0) ((x+r•d) 1) a n b f) =
      evaluation V (actL (x 0) (x 1) a n b f) := by
    have he := combine (fun u v => actL u v a n b f) (fun u v => left_row u v a n b f) x d r
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,← domainEval_val,map_add,map_smul,
      (zero_actions V (h.zero V d) a n b f).2,Submodule.coe_zero,smul_zero,add_zero]
  have R (a : Fin 2) : evaluation V (actR ((x+r•d) 0) ((x+r•d) 1) a n b f) =
      evaluation V (actR (x 0) (x 1) a n b f) := by
    have he := combine_star (fun u v => actR u v a n b f) (fun u v => right_row u v a n b f) x d r
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,← domainEval_val,map_add,map_smul,
      (zero_actions V (h.zero V d) a n b f).1,Submodule.coe_zero,smul_zero,add_zero]
  simp only [comparison,← Realization.pairing,L,R]

lemma clock_shift (h : Null V B d) (r : ℂ) :
    clockRow (vacuumNumber V) ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) 1 =
      clockRow (vacuumNumber V) (x 0) (x 1) (x 2) 1 := by
  have hz : clockRow (vacuumNumber V) (d 0) (d 1) (d 2) 1 = 0 := h (none,0)
  have he : Cells.costTrace V d = 0 := (Ward.vacuum_eval V _ _).symm.trans (clock_zero.mp hz)
  exact congrArg (fun t : ℝ => 2 * (t:ℂ)) (by
    rw [Ward.vacuum_eval,Ward.vacuum_eval]
    exact Cells.trace_invisible V x d he r)

theorem invisible (hs : Single W) (h : Null (kinBase W) B d)
    (r : ℂ) (q : Clause B × T.domain) :
    formula (kinBase W) q ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) 1 =
      formula (kinBase W) q (x 0) (x 1) (x 2) 1 := by
  rcases q with ⟨(_|i|q),u⟩
  · exact clock_shift _ x d h r
  · exact residual_mix u (vacuum (kinBase W)) i.1 (B.inside i.1 i.2.1.property)
      x d r 1 i.2.2 (h (some (.inl i),u)) (hs.silent (h.zero _ d))
  exact comparison_shift _ x d h r q

end ChargeLimit.OneField
