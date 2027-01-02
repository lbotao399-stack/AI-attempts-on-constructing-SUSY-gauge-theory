import EvenEnvelope.Events

/-! Two inequalities for one fixed regulator. Testing just the unprojected even words forces a bound on the entire capped mass. The capped mass controls mixed words of any total degree. -/
namespace XuGap.EvenEnvelope
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GaugeMass
open MeasureTheory
open ModeProduct (spectrum weight leading)
open CappedModes (envelope)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (g : gaugeDensity β U ≠ 0) (lo : 2 ≤ n) (even : Even n)
    (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ) (hk : Even k)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)
local notation "G" => gaugeDensity β U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (a : ℝ) (ha : 0 < a) (p : a ≤ 1) (hβ : 0 ≤ β)
    (E : Set (Config n))
local notation "Q" => fun A : Config n => CappedModes.density β A (Real.sqrt a) k
local notation "I" => fun (j : ℕ) (A : Config n) => a^(j/2) * ModeProduct.density β A j
open OrderedBound (length)
open MeasurableMaximum (tests request)
variable (C : ℝ)

def pure : Prop :=
  ∀ j ∈ degrees k, ∀ F : Config n → Fin j → Slot n → ℂ,
    tests a (fun _ _ => 1) F →
    ‖actualU1SourceFunctional _ (request β lo even a ha hβ F)‖ ≤ C

def mixed : Prop :=
  ∀ q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩, (∀ i, BareBound.BoundedRow (fun A => q.rows A i)) →
    ∀ (B : Fin q.degree → ℝ) (s : Finset (Fin q.degree)), s.card ≤ k →
      (∀ A i, i ∈ s → ∃ f : Slot n → ℂ,
        q.rows A i = smearedGluinoRow a f ∧ a^2 * length f ≤ B i) →
      (∀ A i, i ∉ s → ∃ f : Slot n → ℂ,
        q.rows A i = equationRow a masslessTuning A f ∧
        a * Real.sqrt a * length f ≤ B i) →
      ‖actualU1SourceFunctional _ q‖ ≤ C * ∏ i, B i

theorem restrict (h : mixed β lo even k a ha hβ C) :
    pure β lo even k a ha hβ C := by
  intro j e F b
  have u := (member k).mp e
  let q := request β lo even a ha hβ F
  have t : ∀ i, BareBound.BoundedRow (fun A => q.rows A i) :=
    fun i => MeasurableMaximum.constant (b.1 i) (((a^2*Real.sqrt a):ℝ):ℂ)
  have m := h q t (fun _ => 1) Finset.univ
    (by rw [Finset.card_univ,Fintype.card_fin]; exact u.1)
    (fun A i _ => ⟨F A i,rfl,(b.2 A).1 i⟩) (fun _ i h => (h (Finset.mem_univ i)).elim)
  simpa only [Finset.prod_const_one,mul_one] using m

theorem test (h : pure β lo even k a ha hβ C) {j : ℕ} (e : j ∈ degrees k) :
    value β j a (Set.univ : Set (Config n)) ≤ C := by
  have u := MeasurableMaximum.all (n:=n) β lo even a ha hβ Set.univ ((member k).mp e).2
  obtain ⟨F,b,w⟩ := (MeasurableMaximum.actual β lo even a ha hβ _ _ u).1
  exact w.trans_le (h _ e F b)

local notation "M" => CappedModes.total (n:=n) β (Real.sqrt a) k

theorem univ : ratio β k a (Set.univ : Set (Config n)) = M / Z := by
  rw [ratio,Measure.restrict_univ,CappedModes.total]

include p

include hk in
theorem force (h : pure β lo even k a ha hβ C) :
    M ≤ ((degrees k).card * C) * Z := by
  apply (div_le_iff₀ (BareBound.zero_mass β lo even)).mp
  rw [← univ]
  refine (cover β lo even k hk a ha p Set.univ).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
    (fun j e => test β lo even k a ha hβ C h (j:=j) e)

include lo even ha hβ in
theorem supply (h : M ≤ C * Z) :
    mixed β lo even k a ha hβ C := by
  intro q y B s l b e
  exact (CappedModes.physical β lo even a ha p hβ q y B s b e k l).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ (BareBound.zero_mass β lo even)).mpr h)
      (CappedModes.row_product β lo even a ha hβ q B s b e))

end

/-! One probability margin is necessary for the pure even family. It is sufficient for the mixed family with no restriction on the number of equation positions. -/
section
open ActualFiniteSU2OverlapU01
variable (q : ActualU1FiniteStages) (k : ℕ) (hk : Even k) (pos : 1 ≤ k)
    (u : ∀ i, (q i).spacing ≤ 1)
local notation "A" => fun i => FixedRegulator.spacing (q i)
local notation "B" => fun i => FixedRegulator.beta (q i)
local notation "N" => fun i => Geometry.n (FixedRegulator.geometry (q i))
local notation "V" => fun i => CappedModes.total (n:=N i) (B i) (Real.sqrt (A i)) k
local notation "Y" => fun i => CappedModes.fraction (n:=N i) (B i) (Real.sqrt (A i)) k
local notation "Z" => fun i => Complex.re (actualU1VacuumDenominator (q i))

def unprojected :=
  ∃ C : ℝ, ∀ i, pure (q i).beta (q i).geometry.lower (q i).geometry.even k (q i).spacing
    (q i).spacing_pos (q i).beta_nonneg C

def physical :=
  ∃ C : ℝ, ∀ i, mixed (q i).beta (q i).geometry.lower (q i).geometry.even k (q i).spacing
    (q i).spacing_pos (q i).beta_nonneg C

def margin := ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ i, θ ≤ Y i θ

theorem smaller (p : physical q k) : unprojected q k := by
  obtain ⟨C,h⟩ := p
  exact ⟨C,fun i => restrict _ _ _ _ _ _ _ C (h i)⟩

include u pos

include hk in
theorem necessary (p : unprojected q k) : margin q k := by
  obtain ⟨C,h⟩ := p
  have b : ∃ K : ℝ, 1 ≤ K ∧ ∀ i, V i ≤ K * Z i := by
    refine ⟨max 1 ((degrees k).card * C),le_max_left _ _,fun i => ?_⟩
    have z := BareBound.zero_mass (q i).beta (q i).geometry.lower (q i).geometry.even
    exact (force (q i).beta (q i).geometry.lower (q i).geometry.even k hk (q i).spacing
      (q i).spacing_pos (u i) (q i).beta_nonneg C (h i)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) z.le)
  exact (CappedModes.uniform q k u pos).mp b

theorem sufficient (p : margin q k) : physical q k := by
  obtain ⟨C,_,h⟩ := (CappedModes.uniform q k u pos).mpr p
  exact ⟨C,fun i => supply (q i).beta (q i).geometry.lower (q i).geometry.even k (q i).spacing
    (q i).spacing_pos (u i) (q i).beta_nonneg C (h i)⟩

include hk

theorem iff_pure : unprojected q k ↔ margin q k :=
  ⟨necessary q k hk pos u,fun p => smaller q k (sufficient q k pos u p)⟩

theorem iff_mixed : physical q k ↔ margin q k :=
  ⟨fun p => necessary q k hk pos u (smaller q k p),sufficient q k pos u⟩

end

end
end XuGap.EvenEnvelope
#print axioms XuGap.EvenEnvelope.pure
#print axioms XuGap.EvenEnvelope.mixed
#print axioms XuGap.EvenEnvelope.restrict
#print axioms XuGap.EvenEnvelope.test
#print axioms XuGap.EvenEnvelope.univ
#print axioms XuGap.EvenEnvelope.force
#print axioms XuGap.EvenEnvelope.supply
#print axioms XuGap.EvenEnvelope.unprojected
#print axioms XuGap.EvenEnvelope.physical
#print axioms XuGap.EvenEnvelope.margin
#print axioms XuGap.EvenEnvelope.smaller
#print axioms XuGap.EvenEnvelope.necessary
#print axioms XuGap.EvenEnvelope.sufficient
#print axioms XuGap.EvenEnvelope.iff_pure
#print axioms XuGap.EvenEnvelope.iff_mixed
