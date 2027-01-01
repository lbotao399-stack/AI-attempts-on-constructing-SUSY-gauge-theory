import SectorGap.ChargeDomain
import XuGap.WeakVariation

/-!
# Components of the physical momentum on the Hamiltonian domain

The ratio p_j / p_0 is bounded by one on the forward cone. At the
apex the momentum vanishes. This implements the exact lower-index
convention for all four generators using the same joint spectrum.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap.Charges
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (X : ContinuumSector S L ι)

def translationOp (j : Fin 4) : H →ₗ.[ℂ] H :=
  ⟨S.resolution.smooth,S.resolution.smooth.subtype.comp (X.fields.susy.P j)⟩

theorem translation_sym (j : Fin 4) :
    (translationOp X j).IsFormalAdjoint (translationOp X j) :=
  fun u v => X.symmetric j u v

theorem keep (j : Fin 4) (e : ℝ) (v : S.resolution.smooth) (h : S.cut e v = (v : H)) :
    S.cut e (X.fields.susy.P j v) = (X.fields.susy.P j v : H) := by
  apply tendsto_nhds_unique (((S.cut e).continuous.tendsto _).comp
    (S.cut_tendsto (X.fields.susy.P j v)))
  refine (S.cut_tendsto _).congr' (Eventually.of_forall fun n => ?_)
  change S.cut n (X.fields.susy.P j v) = S.cut e (S.cut n (X.fields.susy.P j v))
  rw [X.generators j _ (Nat.cast_nonneg n),← ContinuousLinearMap.mul_apply,
    ← (S.cut_comm (momentum_bounded j n) e).eq,ContinuousLinearMap.mul_apply,h]

theorem translation_essential (j : Fin 4) : Essential (translationOp X j) :=
  Essential.of_exhaustion (translation_sym X j) (fun n => S.cut n)
    (fun n => (S.cut_band n).hermitian) (fun n => (S.cut_band n).idem)
    (fun n => X.energy.domain n (Nat.cast_nonneg _)) (fun n => keep X j n) S.cut_tendsto

def velocity (j : Fin 4) (p : FourMomentum) : ℂ :=
  if ‖p.2‖ ≤ p.1 then ((component j p / p.1 : ℝ) : ℂ) else 0

theorem speed (j : Fin 4) (p : FourMomentum) : ‖velocity j p‖ ≤ 1 := by
  unfold velocity
  split
  next hp =>
    rw [Complex.norm_real,norm_div,Real.norm_of_nonneg ((norm_nonneg _).trans hp)]
    rcases ((norm_nonneg _).trans hp).eq_or_lt with h|h
    · rw [← h,div_zero]; exact zero_le_one
    · exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact component_future j p hp)
  · simp

theorem velocity_bounded (j : Fin 4) : BoundedSymbol (velocity j) :=
  ⟨Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst)
    (Complex.continuous_ofReal.measurable.comp ((component_continuous j).measurable.div
      measurable_fst)) measurable_const,1,speed j⟩

theorem symbol (j : Fin 4) (e : ℝ) (p : FourMomentum) :
    velocity j p * momentumSymbol 0 e p = momentumSymbol j e p := by
  by_cases hp : ‖p.2‖ ≤ p.1 ∧ p.1 ≤ e
  · rw [velocity,if_pos hp.1,momentumSymbol,momentumSymbol,if_pos hp,if_pos hp,
      component_zero,← Complex.ofReal_mul]
    by_cases h : p.1 = 0
    · have z := norm_le_zero_iff.mp ((component_future j p hp.1).trans_eq h)
      simp [h,z]
    · rw [div_mul_cancel₀ _ h]
  · simp [momentumSymbol,hp]

theorem relative (j : Fin 4) (v : S.resolution.smooth) :
    (X.fields.susy.P j v : H) = S.read (velocity j) (X.fields.susy.P 0 v) := by
  apply tendsto_nhds_unique (S.cut_tendsto _)
  refine (((S.read (velocity j)).continuous.tendsto _).comp
    (S.cut_tendsto (X.fields.susy.P 0 v))).congr' (Eventually.of_forall fun n => ?_)
  change S.read (velocity j) (S.cut n (X.fields.susy.P 0 v)) = S.cut n (X.fields.susy.P j v)
  rw [X.generators 0 _ (Nat.cast_nonneg n),X.generators j _ (Nat.cast_nonneg n),
    ← ContinuousLinearMap.mul_apply,← S.mul (velocity_bounded j) (momentum_bounded 0 n),
    show (fun p => velocity j p * momentumSymbol 0 n p) = momentumSymbol j n from
      funext (symbol j n)]

theorem dominates (j : Fin 4) (v : S.resolution.smooth) :
    ‖X.fields.susy.P j v‖ ≤ ‖X.fields.susy.P 0 v‖ := by
  have b := S.cost (velocity_bounded j) 1 (speed j)
  change ‖(X.fields.susy.P j v : H)‖ ≤ ‖(X.fields.susy.P 0 v : H)‖
  rw [relative X j]
  exact ((S.read (velocity j)).le_of_opNorm_le b _).trans_eq (one_mul _)

theorem cut_momentum (j : Fin 4) {x : H} (a : x ∈ (translationOp X j)†.domain) (n : ℕ) :
    (X.fields.susy.P j (cutVector X n x) : H) = S.cut n ((translationOp X j)† ⟨x,a⟩) :=
  Essential.project X.fields.susy.dense (translation_sym X j)
    (S.cut n) (S.cut_band n).hermitian (S.cut_band n).idem
    (X.energy.domain n (Nat.cast_nonneg _)) (keep X j n) ⟨x,a⟩

theorem criterion (j : Fin 4) (x : H) :
    x ∈ (translationOp X j)†.domain ↔
      ∃ B : ℝ, ∀ n, ‖X.fields.susy.P j (cutVector X n x)‖ ≤ B := by
  constructor
  · intro a
    refine ⟨‖(translationOp X j)† ⟨x,a⟩‖,fun n => ?_⟩
    change ‖(X.fields.susy.P j (cutVector X n x) : H)‖ ≤ _
    rw [cut_momentum X j a]
    exact X.energy.core_contract (Nat.cast_nonneg n) _
  · rintro ⟨B,h⟩
    exact Essential.domain_of_bound (translation_sym X j) (fun n => cutVector X n x)
      (S.cut_tendsto x) B h

theorem component_domain (j : Fin 4) {x : H} (a : x ∈ (translationOp X 0)†.domain) :
    x ∈ (translationOp X j)†.domain := by
  obtain ⟨B,h⟩ := (criterion X 0 x).mp a
  exact (criterion X j x).mpr ⟨B, fun n => (dominates X j _).trans (h n)⟩

def lower {x : H} (a : x ∈ (translationOp X 0)†.domain) (j : Fin 4) : H :=
  (translationOp X j)† ⟨x,component_domain X j a⟩

theorem lower_limit {x : H} (a : x ∈ (translationOp X 0)†.domain) (j : Fin 4) :
    Tendsto (fun n => (X.fields.susy.P j (cutVector X n x) : H)) atTop (𝓝 (lower X a j)) :=
  (S.cut_tendsto _).congr' (Eventually.of_forall fun n =>
    (cut_momentum X j (component_domain X j a) n).symm)

end SectorGap.Charges

#print axioms SectorGap.Charges.translation_sym
#print axioms SectorGap.Charges.keep
#print axioms SectorGap.Charges.translation_essential
#print axioms SectorGap.Charges.speed
#print axioms SectorGap.Charges.velocity_bounded
#print axioms SectorGap.Charges.symbol
#print axioms SectorGap.Charges.relative
#print axioms SectorGap.Charges.dominates
#print axioms SectorGap.Charges.cut_momentum
#print axioms SectorGap.Charges.criterion
#print axioms SectorGap.Charges.component_domain
#print axioms SectorGap.Charges.lower_limit
