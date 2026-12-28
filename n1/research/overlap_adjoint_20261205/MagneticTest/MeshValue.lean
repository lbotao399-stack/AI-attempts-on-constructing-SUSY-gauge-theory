import MeshLinear

/-!
# Only the translated copy of one shrinking product is tested at each resolution
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

def meshRead (b : Micro S) (m : ℕ) (z : MagCoord × MagCoord) :=
  rawRead b (rawMass b (meshCell (m+3) z.1)) (rawMass b (meshCell (m+3) z.2))

def AtCenters (L : OrderedBoxes v w d A l) (k : ℕ → MagCoord × MagCoord → ℂ) : Prop :=
  ∀ F : Set (MagCoord × MagCoord), IsCompact F → F ⊆ offPeriods →
    ∀ᶠ m in atTop, ∀ u i : FlatSite (m+3), (meshPoint u,meshPoint i) ∈ F →
      Tendsto (fun t => meshRead (L.stage t) m (meshPoint u,meshPoint i)) inOrder
        (𝓝 (k m (meshPoint u,meshPoint i) * ((cellVolume S (m+3):ℂ)^2)))

def sameValue (L : OrderedBoxes v w d A l) (m : ℕ) (u i : FlatSite (m+3)) (r : ℂ) :=
  Tendsto (fun t => meshRead (L.stage t) m (meshPoint u,meshPoint i)) inOrder
    (𝓝 (r * ((cellVolume S (m+3):ℂ)^2)))

theorem center_real {m : ℕ} {u i : FlatSite (m+3)} {r : ℂ}
    (h : sameValue L m u i r) :
    r.im = 0 ∧ Tendsto (fun t => testPair (L.stage t) (meshCell (m+3) (meshPoint u))
      (meshCell (m+3) (meshPoint i))) inOrder (𝓝 (r.re * cellVolume S (m+3)^2)) := by
  have p : 2 < m+3 := by omega
  have b := (Complex.continuous_im.tendsto _).comp h
  have a := (Complex.continuous_re.tendsto _).comp h
  have q : 0 < cellVolume S (m+3) := by
    have c := S.period_pos
    unfold cellVolume
    positivity
  simp only [Function.comp_def,←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add] at b
  have y : r.im * cellVolume S (m+3)^2 = 0 := by
    apply tendsto_nhds_unique b
    simp only [meshRead,read_original _ _ _ (mesh_nonneg p _) (mesh_nonneg p _),
      Complex.ofReal_im]
    exact tendsto_const_nhds
  refine ⟨(mul_eq_zero.mp y).resolve_right (pow_ne_zero _ q.ne'),?_⟩
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at a
  exact a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.center_real
