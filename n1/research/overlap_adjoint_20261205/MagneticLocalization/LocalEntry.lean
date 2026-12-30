import LocalProbability

/-!
# Measurable polarized entries in the original Fock representation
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure
  infer_instance

variable {H : Paths n m} [MeasurableSpace H.past] {P Q : record H}

theorem seen.column (p : seen P) (u : Fields m) :
    StronglyMeasurable (fun z : Config m × H.past => actColumn (P z.1 z.2)ᴴ u) := by
  refine (flatten n).symm.toLinearMap.continuous_of_finiteDimensional.comp_stronglyMeasurable
    (f:=fun z : Config m × H.past => (P z.1 z.2)ᴴ *ᵥ flatten m u) ?_
  apply Measurable.stronglyMeasurable
  apply measurable_pi_lambda
  intro j
  simp only [Matrix.mulVec,dotProduct,conjTranspose_apply]
  refine Finset.measurable_sum _ fun l _ => Measurable.mul ?_ measurable_const
  exact (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp (p l j)

def crossRead (l r : State n) (x y w : Fields n) :=
  (⟪l,insertField x (insertField (gridJ physicalJ y) (createPair w r))⟫_ℂ).re

theorem cross_sub (l r : State n) (x y w : Fields n) :
    response l r (x-y) w = crossRead l r x x w - crossRead l r y x w -
      (crossRead l r x y w - crossRead l r y y w) := by
  have m (u v : Fields n) (b : State n) :
      insertField (u-v) b = insertField u b - insertField v b := by
    rw [sub_eq_add_neg,insert_add,show -v = (-1:ℂ) • v by simp,insert_scale,neg_one_smul,
      sub_eq_add_neg]
  unfold response crossRead
  simp only [createPair,field_sub,m,map_sub,inner_sub_right,Complex.sub_re]
  ring

theorem cross_norm (l r : State n) (x y w : Fields n) :
    ‖crossRead l r x y w‖ ≤ ‖l‖ * (‖x‖ * (‖y‖ * (‖w‖ * (‖w‖ * ‖r‖)))) := by
  unfold crossRead createPair
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  rw [fieldJ_norm]
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ((insert_norm _ _).trans ?_) (norm_nonneg _)
  rw [fieldJ_norm]

theorem compose_insert {α V W : Type} [MeasurableSpace α] [TopologicalSpace V] [TopologicalSpace W]
    {g : V → W → W} (r : Continuous (fun z : V × W => g z.1 z.2))
    {a : α → V} {b : α → W} (p : StronglyMeasurable a) (q : StronglyMeasurable b) :
    StronglyMeasurable (fun x => g (a x) (b x)) := r.comp_stronglyMeasurable (p.prodMk q)

theorem cross_meas {α : Type} [MeasurableSpace α] (l : State n) {r : α → State n}
    {x y w : α → Fields n} (b : StronglyMeasurable r) (u : StronglyMeasurable x)
    (v : StronglyMeasurable y) (q : StronglyMeasurable w) :
    StronglyMeasurable fun z => crossRead l (r z) (x z) (y z) (w z) := by
  have s {f : α → Fields n} {g : α → State n} (p : StronglyMeasurable f)
      (h : StronglyMeasurable g) : StronglyMeasurable (fun z => insertField (f z) (g z)) :=
    compose_insert (g:=fun (x : Fields n) (y : State n) => insertField x y)
      (continuous_insert (n:=n) (v:=Prod.fst) (f:=Prod.snd) continuous_fst continuous_snd) p h
  have hw := s q (s ((continuous_partner n).comp_stronglyMeasurable q) b)
  have hx := s u (s ((continuous_partner n).comp_stronglyMeasurable v) hw)
  have hm : StronglyMeasurable (fun z => ⟪l,insertField (x z)
      (insertField (gridJ physicalJ (y z)) (createPair (w z) (r z)))⟫_ℂ) :=
    stronglyMeasurable_const.inner hx
  exact Complex.continuous_re.comp_stronglyMeasurable hm

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.seen.column
#print axioms XuGap.MagneticGrid.Centered.cross_sub
#print axioms XuGap.MagneticGrid.Centered.cross_norm
#print axioms XuGap.MagneticGrid.Centered.compose_insert
#print axioms XuGap.MagneticGrid.Centered.cross_meas

/-!
# Undivided integrability of every signed choice at finite cutoff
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
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

def boundedRecord {H : Paths n m} (P : record H) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ V a i, ‖matrixRows P V a i‖ ≤ C

theorem paidRows.bounded {H : Paths n m} {P : record H} {r s : ℝ} (h : paidRows P r s) :
    boundedRecord P := by
  refine ⟨Real.sqrt s,Real.sqrt_nonneg _,fun V a i => ?_⟩
  apply Real.le_sqrt_of_sq_le
  simpa only [matrixRows,unit_norm,one_pow,mul_one] using (h V a).bound (fieldUnit i 0)

variable {H : Paths b.side S.n} {P Q T : record H}

def alongRow (P : record H) (i : RootColor S.n) (z : Config S.n × H.past) :=
  matrixRows P z.1 z.2 i

def crossDensity (b : Micro S) {H : Paths b.side S.n} (P Q T : record H)
    (i j : RootColor S.n) (z : Config S.n × H.past) :=
  let U := H.source z.1 z.2
  40 * (Real.exp (-b.u) * twistedGauge b.β U) *
    crossRead (plusKet b.side) (fineKet U) (alongRow P i z) (alongRow Q i z) (alongRow T j z)

theorem crossDensity_bound (p : boundedRecord P) (q : boundedRecord Q) (t : boundedRecord T) :
    ∃ C : ℝ, ∀ i j z, ‖crossDensity b P Q T i j z‖ ≤ C := by
  obtain ⟨A,hA,f⟩ := p
  obtain ⟨B,hB,g⟩ := q
  obtain ⟨D,hD,w⟩ := t
  refine ⟨40 * (Real.exp (-b.u) * Real.exp b.β ^ (6*b.side^4)) *
      (A * (B * (D * D))),fun i j z => ?_⟩
  let U := H.source z.1 z.2
  obtain ⟨_,r,e⟩ := plus_choice b.side
  obtain ⟨_,s,m⟩ := fine_choice U
  dsimp only [crossDensity,alongRow]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) (mul_nonneg (Real.exp_pos _).le
    (gauge_positive b.β U))),e,m]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (gauge_ceiling _ b.nonneg U) (by positivity))
    (by norm_num)) ((cross_norm _ _ _ _ _).trans ?_) (norm_nonneg _) (by positivity)
  rw [roster_norm,roster_norm,one_mul,mul_one]
  gcongr
  · exact f _ _ _
  · exact g _ _ _
  · exact w _ _ _
  · exact w _ _ _

variable [MeasurableSpace H.past]

theorem crossDensity_meas (a : historyLaw H) (p : seen P) (q : seen Q) (t : seen T)
    (i j : RootColor S.n) : StronglyMeasurable (crossDensity b P Q T i j) := by
  have r := (ket_strong b.side).comp_measurable a.source
  have e := cross_meas (plusKet b.side) r (p.column (fieldUnit i 0))
    (q.column (fieldUnit i 0)) (t.column (fieldUnit j 0))
  have g := ((measurable_twisted b.β).comp a.source).stronglyMeasurable
  exact (stronglyMeasurable_const.mul (stronglyMeasurable_const.mul g)).mul e

theorem crossDensity_int (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (t : seen T)
    (u : boundedRecord P) (v : boundedRecord Q) (w : boundedRecord T)
    (i j : RootColor S.n) : Integrable (crossDensity b P Q T i j) a.law := by
  obtain ⟨C,h⟩ := crossDensity_bound u v w
  exact (integrable_const C).mono' (crossDensity_meas a p q t i j).aestronglyMeasurable
    (Eventually.of_forall (h i j))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.paidRows.bounded
#print axioms XuGap.MagneticGrid.Centered.crossDensity_bound
#print axioms XuGap.MagneticGrid.Centered.crossDensity_meas
#print axioms XuGap.MagneticGrid.Centered.crossDensity_int
