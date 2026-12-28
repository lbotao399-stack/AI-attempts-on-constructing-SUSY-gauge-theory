import LocalBounds.ScaleFamily
import LocalBounds.VaryWords

/-!
# Uniform separated products, with no projection between the factors

The order of the two sites and each original dyadic index are retained.
The parameter set contains the normalized separation and the unit scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} (loc : F.Local g pos t)
    {a : Bool → Λ} {Δ C : Bool → ℝ} {d : ℕ}
    (low : ∀ i, pointLow (F.point (a i)) (Δ i) (C i))
    (cap : ∀ i, Δ i ≤ d) {w : Momentum} (hw : w 0 = 0) (hu : ‖w‖ = 1)
    {z : ℝ} (hz : 1 ≤ z) (hr : 1 ≤ r)

def Compose.scaleSites (w : Momentum) (z : ℝ) (hr : 1 ≤ r) (j : ℕ) : Ops D :=
  let sg := unitGenerators g (zero_lt_one.trans_le hr)
  let sp := unit_positive s (zero_lt_one.trans_le hr) pos
  let U (i : Bool) := siteRead sg sp (unitPoint (low i) (cap i) hr) j (sitePosition w z i)
  U false * U true

include loc hw hu in
theorem Compose.separated_uniform :
    ∃ (n : ℕ) (M : ℝ), ∀ z : ℝ, 1 ≤ z → ∀ r : ℝ, ∀ hr : 1 ≤ r,
      wholeBounds (unitSector s (zero_lt_one.trans_le hr)) (scaleSites g pos low cap w z hr) M n := by
  let K := Ici (1:ℝ) × Ici (1:ℝ)
  let σ (p : K) := unitSector s (zero_lt_one.trans_le p.2.property)
  let G (p : K) := scaleFamily g pos loc low cap hw hu p.1.property p.2.property
  let B (p : K) := scaleAverage g pos loc low cap hw hu p.1.property p.2.property
  let U (p : K) := scaleSites g pos low cap w p.1 p.2.property
  have ne : 0 ≤ scaleCost F a C d :=
    (Chart.cost_nonneg _).trans (scale_cost low cap (le_refl (1:ℝ)) false)
  obtain ⟨n,M,h⟩ := varying_words σ G ne [false,true] (by decide)
    (fun _ => innerTime) B (fun p => scale_average g pos loc low cap hw hu p.1.property p.2.property)
    U (by
      intro p j
      simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      rfl)
  exact ⟨n,M,fun z hz r hr => h (⟨z,hz⟩,⟨r,hr⟩)⟩

def Compose.scaleWord (r Δ : ℝ) (W : ℕ → Ops D) : ℕ → Ops D :=
  fun j => (↑(r^Δ) : ℂ) • W j

theorem Compose.scale_position (w : Momentum) (z r : ℝ) (i : Bool) :
    r • sitePosition w z i = sitePosition w (r*z) i := by
  cases i <;> simp only [sitePosition,Bool.false_eq_true,if_false,if_true,
    map_neg,map_smul,smul_neg,smul_smul,mul_div_assoc]

theorem Compose.scale_sites (k j : ℕ) (w : Momentum) (z : ℝ) :
    scaleSites g pos low cap w z (show (1:ℝ) ≤ 2^k from one_le_pow₀ (by norm_num)) (j+k) =
    scaleWord (2^k) (Δ false+Δ true)
      (orderedWord g pos F (a false) (a true) w (2^k*z)) j := by
  unfold scaleSites scaleWord orderedWord
  dsimp only
  rw [unit_site,unit_site,scale_position,scale_position,smul_mul_assoc,mul_smul_comm,
    smul_smul,← Complex.ofReal_mul,← Real.rpow_add (by positivity : 0 < (2:ℝ)^k)]

include loc low cap hw hu in
theorem Compose.scale_words :
    ∃ (n : ℕ) (M : ℝ), ∀ k : ℕ, ∀ z : ℝ, 1 ≤ z →
      wholeBounds (unitSector s (by positivity : 0 < (2:ℝ)^k))
        (scaleWord (2^k) (Δ false+Δ true) (orderedWord g pos F (a false) (a true) w (2^k*z))) M n := by
  obtain ⟨n,M,h⟩ := separated_uniform g pos loc low cap hw hu
  refine ⟨n,M,fun k z hz => ?_⟩
  have h' := whole_offset (h z hz (2^k) (one_le_pow₀ (by norm_num))) k
  simp_rw [scale_sites] at h'
  exact h'

#print axioms XuGap.Compose.separated_uniform
#print axioms XuGap.Compose.scale_position
#print axioms XuGap.Compose.scale_sites
#print axioms XuGap.Compose.scale_words
end XuGap
