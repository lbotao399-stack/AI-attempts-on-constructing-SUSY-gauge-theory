import ChargeLimit.OrbitPatch.Relative

/-! A sufficient pure-gauge estimate for the physical massless pressure with simultaneous period and coupling limits. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}
open Minor (fermionic bosonic)
open LocalHaar (Space put get)
open Fluctuation (pf)
variable {A : Room c} {D : ℕ} {X : Space (Edge N)} {H : NearRay.Disk}
  {B : LocalHaar.Window}
open FlatDet (reference)
open NearRay (toll)
variable {M : Window}
variable {x y z : ℝ}

open Brillouin (pressure intensive)
variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {b v q : ι → ℝ}

def limitCost (N : ℕ+) (x β : ℝ) :=
  (1/x^2 + 1/count N) * (1+Real.log β)

theorem limit (hc : IsCutoff c) (hn : Tendsto (fun i => ((n i).val:ℝ)) l atTop)
    (hb : Tendsto b l atTop) (hv : Tendsto v l atTop)
    (he : ∀ᶠ i in l, (v i)^2 ≤ b i)
    (hs : Tendsto (fun i => limitCost (n i) (v i) (b i)) l (𝓝 0))
    (hq : Tendsto (fun i => q i / count (n i)) l (𝓝 0))
    (hp : ∀ᶠ i in l, bosonic (n i) (b i) c ≤ Real.exp (q i) * pure (n i) (b i) (v i)⁻¹ c) :
    Tendsto (fun i => intensive (n i) (b i) c 0) l (𝓝 (pressure 0)) := by
  obtain ⟨L⟩ := law_exists hc
  obtain ⟨T⟩ := FlatPressure.comparison hc
  have ht := (FlatPressure.mesh_limit hn hb).const_mul T.K
  have hl := (hq.add (hs.const_mul L.K)).neg
  rw [mul_zero] at ht
  rw [mul_zero,add_zero,neg_zero] at hl
  have hx : Tendsto (fun i => FlatPressure.excess (n i) (b i) c 0) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht ?_ ?_
    · filter_upwards [hv.eventually (eventually_ge_atTop L.start),he,hp] with i hi hu hw
      have h := L.lower hc hi hu hw
      rw [growth_div] at h
      exact h
    filter_upwards [hb.eventually (eventually_ge_atTop T.threshold)] with i hi
    exact T.upper hi ⟨le_rfl,zero_le_one⟩
  have hy := Brillouin.finite_limit (u:=fun _ => 0) (fun i => opposite (n i)) hn
    (Eventually.of_forall fun _ => ⟨le_rfl,zero_le_one⟩)
  have hh := hx.add hy
  rw [add_zero] at hh
  have h₀ : Tendsto (fun i => intensive (n i) (b i) c 0 - pressure 0) l (𝓝 0) := by
    simpa only [Brillouin.identity] using hh
  simpa only [sub_add_cancel,zero_add] using h₀.add_const (pressure 0)

end ChargeLimit.OrbitPatch
