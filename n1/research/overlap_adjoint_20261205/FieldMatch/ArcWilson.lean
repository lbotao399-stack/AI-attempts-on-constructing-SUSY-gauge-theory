import ArcReadings

/-!
# From Wilson truncations on individual arcs to tested angular words

The only estimates in this step are on the two primitive integrals.
The coefficient family is finite and shared. An individual error can
depend on the path, spinor, energy and test. No uniformity as the time
of an endpoint goes to zero is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

variable {X : Type} {p : Bool}
  {f : SphereArc → X → ℝ → ℝ → Op H}

structure ArcWilson (C : MultipletChart Z₀ F) (l : Y →ₗ[ℂ] V) (p : Bool)
    (f : SphereArc → X → ℝ → ℝ → Op H) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  v : SphereArc → X → Fin n → Y
  parity : ∀ a x i, SingleParity F p (l (v a x i))
  rem : ∀ a x d, 0 ≤ d → Tendsto
    (fun t => f a x d t - ∑ i, c i t • C.full (l (v a x i)) d) atTop (𝓝 0)

variable (W : ArcWilson C l p f)

theorem ArcWilson.reading (a : SphereArc) (x : X) (j : BandTest H) :
    Tendsto (fun t => j.probe p (f a x j.d t) -
      ∑ i, W.c i t • band_eval C l j (W.v a x i)) atTop (𝓝 0) := by
  have h := (j.probe p).continuous.continuousAt.tendsto.comp (W.rem a x j.d j.nonneg)
  rw [map_zero] at h
  have e (i : Fin W.n) :
      band_eval C l j (W.v a x i) = j.probe p (C.full (l (W.v a x i)) j.d) := by
    cases p
    · exact even_eval C l j (W.parity a x i)
    exact odd_eval C l j (W.parity a x i)
  simpa only [Function.comp_def,map_sub,map_sum,map_smul,e] using h

def ArcWilson.coefficient (W : ArcWilson C l p f) (D : SphereModes A) (u : A)
    (x : X) (i : Fin W.n) := D.sample (fun a => W.v a x i) u

theorem ArcWilson.graded (D : SphereModes A) (u : A) (x : X) (i : Fin W.n) :
    SingleParity F p (l (W.coefficient D u x i)) := by
  intro t
  simp only [coefficient,SphereModes.sample_apply,map_sum,map_smul,
    fun a => W.parity a x i t,smul_zero,Finset.sum_const_zero]

theorem ArcWilson.truncation (D : SphereModes A) (u : A) (x : X) (j : BandTest H) :
    Tendsto (fun t => D.sample (fun a => j.probe p (f a x j.d t)) u -
      ∑ i, W.c i t • band_eval C l j (W.coefficient D u x i)) atTop (𝓝 0) := by
  have h := tendsto_finset_sum (D.weights u).support (fun a _ =>
    (W.reading a x j).const_smul (D.weights u a))
  simp only [smul_zero,Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards with t
  simp only [coefficient,SphereModes.sample_apply,map_sum,map_smul,smul_sub,Finset.smul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (D.weights u).support)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

#print axioms XuGap.EnergyUnits.ArcWilson.reading
#print axioms XuGap.EnergyUnits.ArcWilson.graded
#print axioms XuGap.EnergyUnits.ArcWilson.truncation
end EnergyUnits
end XuGap
