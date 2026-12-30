import ApartPrice
import ApartKernel

/-!
# Four transported columns before any microscopic division
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

theorem split_norm (l r : State n) (x y z w : Fields n) :
    ‖splitRead l r x y z w‖ ≤ ‖l‖ * (‖x‖ * (‖y‖ * (‖z‖ * (‖w‖ * ‖r‖)))) := by
  refine (norm_inner_le_norm _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  rw [fieldJ_norm]
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  rw [fieldJ_norm]

theorem split_meas {α : Type} [MeasurableSpace α] (l : State n) {r : α → State n}
    {x y z w : α → Fields n} (b : StronglyMeasurable r) (u : StronglyMeasurable x)
    (v : StronglyMeasurable y) (p : StronglyMeasurable z) (q : StronglyMeasurable w) :
    StronglyMeasurable fun a => splitRead l (r a) (x a) (y a) (z a) (w a) := by
  have s {f : α → Fields n} {g : α → State n} (p : StronglyMeasurable f)
      (h : StronglyMeasurable g) : StronglyMeasurable (fun a => insertField (f a) (g a)) :=
    compose_insert (g:=fun (x : Fields n) (y : State n) => insertField x y)
      (continuous_insert (n:=n) (v:=Prod.fst) (f:=Prod.snd) continuous_fst continuous_snd) p h
  exact stronglyMeasurable_const.inner (s u (s ((continuous_partner n).comp_stronglyMeasurable v)
    (s p (s ((continuous_partner n).comp_stronglyMeasurable q) b))))

variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {H : Paths b.side S.n} {P : record H}

def splitDensity (b : Micro S) {H : Paths b.side S.n} (P : record H)
    (u : Fin 4 → RootColor S.n) (V : Config S.n) (z : H.past) :=
  let U := H.source V z
  let X := matrixRows P V z
  splitRead (plusKet b.side) ((vacuum b).v U) (X (u 0)) (X (u 1)) (X (u 2)) (X (u 3))

theorem split_density_eq (P : record H) (u : Fin 4 → RootColor S.n) (V : Config S.n) (z : H.past) :
    let U := H.source V z
    let X := matrixRows P V z
    splitDensity b P u V z = ((Real.exp (-b.u) * twistedGauge b.β U : ℝ) : ℂ) *
      splitRead (plusKet b.side) (fineKet U) (X (u 0)) (X (u 1)) (X (u 2)) (X (u 3)) := by
  dsimp only [splitDensity]
  change splitRead _ ((Real.exp (-b.u):ℂ) • (twistedGauge b.β _:ℂ) • fineKet _) _ _ _ _ = _
  simp only [splitRead,between,map_smul,inner_smul_right,Complex.ofReal_mul,mul_assoc]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.split_norm
#print axioms XuGap.MagneticGrid.Centered.split_meas
#print axioms XuGap.MagneticGrid.Centered.split_density_eq

/-!
# Measurability on every held fiber for arbitrary fine densities
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {H : Paths n m} [MeasurableSpace H.past] {P : record H}

theorem seen.fixed_column (p : seen P) (V : Config m) (i : RootColor m) :
    StronglyMeasurable (fun z => matrixRows P V z i) := by
  have c : Measurable (fun z : H.past => (V,z)) := measurable_const.prodMk measurable_id
  unfold matrixRows
  refine (flatten n).symm.toLinearMap.continuous_of_finiteDimensional.comp_stronglyMeasurable
    (f:=fun z : H.past => (P V z)ᴴ *ᵥ flatten m (fieldUnit i 0)) ?_
  apply Measurable.stronglyMeasurable
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mulVec,dotProduct,conjTranspose_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ measurable_const
  exact (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp ((p l j).comp c)

theorem historyLaw.fixed_source (a : historyLaw H) (V : Config m) :
    Measurable (H.source V) := a.source.comp (measurable_const.prodMk measurable_id)

theorem split_fixed (a : historyLaw H) (p : seen P) (u : Fin 4 → RootColor m) (V : Config m)
    (x : Density n) :
    Measurable (fun z =>
      splitRead (plusKet n) (x.v (H.source V z))
        (matrixRows P V z (u 0)) (matrixRows P V z (u 1))
        (matrixRows P V z (u 2)) (matrixRows P V z (u 3))) := by
  have t := x.meas.comp_measurable (a.fixed_source V)
  exact (split_meas (plusKet n) t (p.fixed_column V (u 0)) (p.fixed_column V (u 1))
    (p.fixed_column V (u 2)) (p.fixed_column V (u 3))).measurable

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.seen.fixed_column
#print axioms XuGap.MagneticGrid.Centered.historyLaw.fixed_source
#print axioms XuGap.MagneticGrid.Centered.split_fixed

/-!
# Existence of the signed held readings at every fixed cutoff and field
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {H : Paths b.side S.n} {P : record H}

theorem split_ceiling (w : boundedRecord P) :
    ∃ C : ℝ, ∀ u V z, ‖splitDensity b P u V z‖ ≤ C := by
  obtain ⟨A,hA,t⟩ := w
  refine ⟨(Real.exp (-b.u) * Real.exp b.β ^ (6*b.side^4)) * (A * (A * (A * A))),fun u V z => ?_⟩
  let U := H.source V z
  obtain ⟨_,l,e⟩ := plus_choice b.side
  obtain ⟨_,r,p⟩ := fine_choice U
  rw [split_density_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (gauge_positive b.β U)),e,p]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (gauge_ceiling _ b.nonneg U) (Real.exp_pos _).le) ((split_norm _ _ _ _ _ _).trans ?_)
      (norm_nonneg _) (by positivity)
  rw [roster_norm,roster_norm,one_mul,mul_one]
  gcongr <;> exact t _ _ _

variable [MeasurableSpace H.past] {Z : Chain b.side S.n}

theorem split_seen (a : historyLaw H) (p : seen P) (u : Fin 4 → RootColor S.n) (V : Config S.n) :
    Measurable (splitDensity b P u V) := by
  exact split_fixed a p u V (vacuum b)

theorem split_integrable (a : historyLaw H) (q : H.matchesChain Z) (p : seen P)
    (w : boundedRecord P) (u : Fin 4 → RootColor S.n) (V : Config S.n) :
    Integrable (splitDensity b P u V) (a.atPoint V) := by
  haveI := a.finite_at V q
  obtain ⟨C,h⟩ := split_ceiling w
  exact (integrable_const C).mono' (split_seen a p u V).aestronglyMeasurable
    (Eventually.of_forall (h u V))

def signedHeld (b : Micro S) {H : Paths b.side S.n} [MeasurableSpace H.past]
    (a : historyLaw H) (P : record H) (u : Fin 4 → RootColor S.n) (V : Config S.n) :=
  ∫ z, splitDensity b P u V z ∂a.atPoint V

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.split_ceiling
#print axioms XuGap.MagneticGrid.Centered.split_seen
#print axioms XuGap.MagneticGrid.Centered.split_integrable
