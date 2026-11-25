-- SPDX-License-Identifier: Apache-2.0
import YM.Push.BETA_TRANSPORT.Block
import YM.RG.History
import YM.MergeProof.Copse
import Mathlib.Algebra.QuadraticDiscriminant

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Lattice Wilson RG Push.BetaTransport
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

/-- Exact product before forgetting the shared tags. The cost uses the original normalizers. -/
theorem cross_noise_product (β γ : ℝ) (Q V : Config G c) :
    S.noise γ Q V ^ 2 =
    ((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c))) * S.noise β Q V * S.noise (2*γ-β) Q V := by
  simp only [noise_factor, Next.Fluctuations.Sector.prefactor, Gibbs.factor]
  have h (x : ℝ) : Real.exp (-γ*x)^2 =
        Real.exp (-β*x) * Real.exp (-(2*γ-β)*x) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, h]
  have z₁ := (S.penaltyZ_pos (G := G) β).ne'
  have z₂ := (S.penaltyZ_pos (G := G) γ).ne'
  have z₃ := (S.penaltyZ_pos (G := G) (2*γ-β)).ne'
  have hz : ((S.penaltyZ γ G)⁻¹)^2 =
      (S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) *
      (S.penaltyZ β G)⁻¹ * (S.penaltyZ (2*γ-β) G)⁻¹ := by
    field_simp
  simp only [Pressure.Bond]
  rw [pow_right_comm ((S.penaltyZ γ G)⁻¹) _ 2, hz, mul_pow, mul_pow]
  ring

private theorem density_strict (b : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (V : Config G c) : 0 < S.density β U V :=
  lt_of_lt_of_le (inv_pos.mpr (noiseCost_pos S |β|))
    (density_bounds S b (le_refl |β|) U V).1

private theorem output_cont (t : ℝ) (U : Config G f) : Continuous (S.density t U) := by
  change Continuous ((fun x : ℝ × Config G c => S.density x.1 U x.2) ∘
    (fun V : Config G c => (t,V)))
  apply Continuous.comp
  · exact density_cont_all S U
  · exact continuous_const.prodMk continuous_id

/-- No tag remains in this inequality. It holds for every prescribed coarse field. -/
theorem cross_density_pointwise (β γ : ℝ) (U : Config G f) (V : Config G c) :
    S.density γ U V ^ 2 ≤
    ((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c))) * S.density β U V * S.density (2*γ-β) U V := by
  let R := (S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c))
  have hR : 0 ≤ R := pow_nonneg (div_nonneg (mul_nonneg
      (S.penaltyZ_pos (G := G) β).le (S.penaltyZ_pos (G := G) (2*γ-β)).le) (sq_nonneg _)) _
  have hterm (t : S.Choices) :
      (tagWeight S γ t U V)^2 ≤ tagWeight S β t U V * (R * tagWeight S (2*γ-β) t U V) := by
    unfold tagWeight
    rw [mul_pow, cross_noise_product S β γ]
    dsimp [R]
    exact le_of_eq (by ring)
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun t _ => mul_nonneg (S.likelihood_pos U t) (noise_pos S β (S.prediction U t) V).le)
      (fun t _ => mul_nonneg hR (mul_nonneg (S.likelihood_pos U t)
        (noise_pos S (2*γ-β) (S.prediction U t) V).le)) (fun t _ => hterm t)
  unfold StepData.density
  simp only [tagWeight, ← Finset.mul_sum] at hh
  change _ ≤ R * _ * _
  exact hh.trans_eq (by ring)

/-- The second moment of the actual untagged kernel likelihood relative to the old course. -/
theorem cross_density_second_moment (b : S.patch.Branches S.kernel G)
    (β γ : ℝ) (U : Config G f) :
    (∫ V, S.density γ U V ^ 2 / S.density β U V ∂prior G c) ≤
    (S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c)) := by
  let R := (S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c))
  have hc := fun x : ℝ => output_cont S x U
  have hi := ((hc γ).pow 2).div (hc β) (fun V => (density_strict S b β U V).ne')
  calc
    _ ≤ ∫ V, R * S.density (2*γ-β) U V ∂prior G c := by
      apply integral_mono (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((S.density_integrable (2*γ-β) U).const_mul R)
      intro V
      change S.density γ U V ^ 2 / S.density β U V ≤ R * S.density (2*γ-β) U V
      rw [div_le_iff₀ (density_strict S b β U V)]
      exact (cross_density_pointwise S β γ U V).trans_eq (by dsimp [R]; ring)
    _ = R := by rw [integral_const_mul, S.density_total b, mul_one]



/-- The selected pure history supplies the actual outgoing reference stiffness and the branches. -/
theorem selected_course_second_moment (A : History G) (N p m : ℕ) (γ : ℝ)
    (U : Config G (A.S.side (m+1) p)) :
    let T := A.levels.clock.op m p
    let β := A.β N p (m+1)
    (∫ V, T.density γ U V ^ 2 / T.density β U V ∂prior G (A.S.side m p)) ≤
      (T.penaltyZ β G * T.penaltyZ (2*γ-β) G / T.penaltyZ γ G ^ 2) ^
        Fintype.card (Edge (Site (A.S.side m p))) :=
  cross_density_second_moment _ (A.levels.blocks m p).branches _ _ _

private theorem weighted_square_bound {P Q : ℝ} (hP : 0 < P) (z x : ℝ) :
    2*x*((Q-P)*z) ≤ x^2*(Q^2/P-2*Q+P)+P*z^2 := by
  apply (mul_le_mul_iff_of_pos_right hP).mp
  have he : (x^2*(Q^2/P-2*Q+P)+P*z^2)*P -
      2*x*((Q-P)*z)*P = (x*(Q-P)-P*z)^2 := by
    field_simp
    ring
  linarith [sq_nonneg (x*(Q-P)-P*z)]

/-- A finite change of course against an integrable mark after integrating every shared tag.
    The centering constant can be the original conditional source mean. -/
theorem marked_course_response (b : S.patch.Branches S.kernel G) (β γ : ℝ)
    (U : Config G f) (F : Config G c → ℝ) (a : ℝ)
    (hB : Integrable (fun V => (S.density γ U V-S.density β U V)*(F V-a)) (prior G c))
    (hC : Integrable (fun V => S.density β U V*(F V-a)^2) (prior G c)) :
    (∫ V, (S.density γ U V - S.density β U V) * (F V-a) ∂prior G c)^2 ≤
    ((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c)) - 1) *
      ∫ V, S.density β U V * (F V-a)^2 ∂prior G c := by
  let μ := prior G c
  let P := S.density β U
  let Q := S.density γ U
  let z := fun V => F V-a
  let R := (S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
      Fintype.card (Edge (Site c))
  have hc := fun t : ℝ => output_cont S t U
  have hP : Continuous P := hc β
  have hQ : Continuous Q := hc γ
  have pos (V : Config G c) : 0 < P V := density_strict S b β U V
  have hi {g : Config G c → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Continuous (fun V => Q V^2/P V) := (hQ.pow 2).div hP (fun V => (pos V).ne')
  have hmP : ∫ V, P V ∂μ = 1 := S.density_total b β U
  have hmQ : ∫ V, Q V ∂μ = 1 := S.density_total b γ U
  have hj : (∫ V, Q V^2/P V - 2*Q V + P V ∂μ) ≤ R-1 := by
    have h2 : Integrable (fun V => 2*Q V) μ := (hi hQ).const_mul 2
    have h3 : Integrable (fun V => Q V^2/P V-2*Q V) μ := (hi hr).sub h2
    rw [integral_add h3 (hi hP), integral_sub (hi hr) h2, integral_const_mul, hmQ, hmP]
    have hh : (∫ V, Q V^2/P V ∂μ) ≤ R := cross_density_second_moment S b β γ U
    linarith
  let B := ∫ V, (Q V-P V)*z V ∂μ
  let C := ∫ V, P V*(z V)^2 ∂μ
  have hx (x : ℝ) : 2*x*B ≤ x^2*(R-1)+C := by
    calc
      2*x*B = ∫ V, (2*x)*((Q V-P V)*z V) ∂μ := (integral_const_mul ..).symm
      _ ≤ ∫ V, x^2*(Q V^2/P V-2*Q V+P V)+P V*(z V)^2 ∂μ := by
        apply integral_mono (hB.const_mul (2*x))
          (((hi ((hr.sub (continuous_const.mul hQ)).add hP)).const_mul (x^2)).add hC)
        exact fun V => weighted_square_bound (pos V) _ _
      _ = x^2*(∫ V, Q V^2/P V-2*Q V+P V ∂μ)+C := by
        have h1 : Integrable (fun V => x^2*(Q V^2/P V-2*Q V+P V)) μ :=
          (hi ((hr.sub (continuous_const.mul hQ)).add hP)).const_mul (x^2)
        have h2 : Integrable (fun V => P V*(z V)^2) μ := hC
        rw [integral_add h1 h2, integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hj (sq_nonneg x)) le_rfl
  have hd := discrim_le_zero (a := R-1) (b := -2*B) (c := C) (by
    intro x
    nlinarith [hx x])
  change B^2 ≤ (R-1)*C
  unfold discrim at hd
  nlinarith



/-- An untagged total-variation factor, uniform in the incoming field. -/
theorem untagged_course_variation (b : S.patch.Branches S.kernel G) (β γ : ℝ) (U : Config G f) :
    (∫ V, |S.density γ U V - S.density β U V| ∂prior G c) ≤ Real.sqrt
      ((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
         Fintype.card (Edge (Site c)) - 1) := by
  let P := S.density β U
  let Q := S.density γ U
  let F := fun V => if 0 ≤ Q V-P V then (1:ℝ) else -1
  have h₁ (V) : (Q V-P V)*(F V-0) = |Q V-P V| := by
    dsimp [F]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have h₂ (V) : P V*(F V-0)^2 = P V := by dsimp [F]; split_ifs <;> ring
  have hB : Integrable (fun V => (Q V-P V)*(F V-0)) (prior G c) := by
    simp_rw [h₁]
    exact ((S.density_integrable γ U).sub (S.density_integrable β U)).abs
  have hC : Integrable (fun V => P V*(F V-0)^2) (prior G c) := by
    simp_rw [h₂]
    exact S.density_integrable β U
  have h := marked_course_response S b β γ U F 0 hB hC
  change (_ : ℝ)^2 ≤ _ * (∫ V, P V*(F V-0)^2 ∂prior G c) at h
  change (∫ V, (Q V-P V)*(F V-0) ∂prior G c)^2 ≤ _ at h
  simp_rw [h₁, h₂] at h
  have hp : ∫ V, P V ∂prior G c = 1 := S.density_total b β U
  rw [hp, mul_one] at h
  exact Real.le_sqrt_of_sq_le h

open Marker MergeProof.Accent Push.GridApprox.Nil

/-- Finite-response transport of the supplier's actual coarse Census.Poly component majorant.
    The source labels, weights and support of its count are unchanged. -/
theorem physical_loci_course_response {ι : Type*} [DecidableEq ι] {B : Census ι}
    (b : S.patch.Branches S.kernel G) (β γ : ℝ) (w : ι → ℝ) (F : Config G c → Poly B)
    (L : ℝ) (hm : Loci w F L) :
    let C := Real.sqrt (((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
        Fintype.card (Edge (Site c))) - 1)
    Loci w (fun U => Poly.inject (fun i : B.Mode =>
      ∫ V, (S.density γ U V-S.density β U V) • (F V).part i ∂prior G c)) (C*L) := by
  dsimp only
  let C := Real.sqrt (((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
        Fintype.card (Edge (Site c))) - 1)
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  obtain ⟨v,hv,hm,hprice⟩ := hm
  refine ⟨fun i => C*v i, fun i => mul_nonneg hc (hv i), ?_, ?_⟩
  · intro U i
    let D := fun V => S.density γ U V-S.density β U V
    change ‖∫ V, D V • (F V).part i ∂prior G c‖ ≤ C*v i
    calc
      _ ≤ ∫ V, ‖D V • (F V).part i‖ ∂prior G c := norm_integral_le_integral_norm _
      _ ≤ ∫ V, |D V| * v i ∂prior G c := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((((S.density_integrable γ U).sub (S.density_integrable β U)).abs).mul_const (v i))
        filter_upwards with V
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hm V i) (abs_nonneg _)
      _ = (∫ V, |D V| ∂prior G c) * v i := integral_mul_const ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (untagged_course_variation S b β γ U) (hv i)
  · change (∑ i, Poly.toll w i*(C*v i)) ≤ C*L
    calc
      _ = C*wordsPrice w v := by
        unfold wordsPrice
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprice hc



/-- Actual coarse-to-fine conditional read of all components, including the vacuum mode. -/
def courseRead {ι : Type*} [DecidableEq ι] {B : Census ι} (β γ : ℝ)
    (F : Config G c → Poly B) (U : Config G f) : Poly B :=
  Poly.inject (fun i => ∫ V, (S.density γ U V - S.density β U V) • (F V).part i ∂prior G c)

/-- Closed form in the original normalizer and the actual number of coarse bonds. -/
def courseFactor (G : Gauge) (β γ : ℝ) : ℝ :=
  Real.sqrt ((S.penaltyZ β G * S.penaltyZ (2*γ-β) G / S.penaltyZ γ G ^ 2) ^
    Fintype.card (Edge (Site c)) - 1)

/-- Keep all original supports, connected-cover exponents, site incidences and source radii. -/
theorem towed_course_response {ι J : Type*} [DecidableEq ι] {B : Census ι}
    (b : S.patch.Branches S.kernel G) (β γ : ℝ) (w : ι → ℝ) (Y : J → Support c)
    (F : J → Config G c → Poly B) (M : ℕ) (e u : ℝ) (h : Towed w Y F M e u) :
    Towed w Y (fun j => courseRead S β γ (F j)) M e (courseFactor S G β γ * u) := by
  classical
  obtain ⟨v,hs,hH,hL⟩ := h
  let C := courseFactor S G β γ
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨fun j => C*v j, hs.mul_left C, ?_, fun j => physical_loci_course_response S b β γ w _ _ (hL j)⟩
  intro x
  have hh := Push.Local.sumBudget_mul_left (hH x) hc
  convert hh using 1
  ext j
  split_ifs <;> simp_all [mul_assoc]

open MergeProof MergeProof.Menu Extra.Multi Extra.Trajectories
open scoped Classical

/-- Read both arrays actually produced by Volant.reserves, keeping its physical push equality.
    The altered kernel probes those arrays; no new Course/Served certificate is assumed. -/
theorem volant_finite_source_response {V I : Type} [DecidableEq V] [Fintype V] [Fintype I]
    {B : Census V} {R : Rep G f} {E : Rep G c} {D : GaugeDoor R E}
    {N : ℕ} {M d z y k u γ : ℝ} (b : S.patch.Branches S.kernel G)
    (vol : Volant S D N d M z y k u) {o : V → Site f} (w : V → ℝ)
    (q : I → Hat B R) (hw : ∀ i, 0 < w i)
    (ho : Occupancy (S.ratio.parent ∘ o) N) (offer : Offer o q w R.p.B d M) :
    ∃ (F : Support c → Config G c → Poly B) (K : Box c → Config G c → Poly B),
      S.push R.beta (Expense q w S) = play E B K (fun U => ∑ i, F i U) ∧
      Towed w id (fun j => courseRead S R.beta γ (F j)) E.p.B z (courseFactor S G R.beta γ * k) ∧
      Towed w Prod.fst (fun j => courseRead S R.beta γ (K j)) E.p.B y (courseFactor S G R.beta γ * u) := by
  obtain ⟨F,K,hF,_,hK,_,hpush,_,_⟩ := (vol.reserves q hw ho offer).buyer
  exact ⟨F,K,hpush,towed_course_response S b R.beta γ w id F E.p.B z k hF,
    towed_course_response S b R.beta γ w Prod.fst K E.p.B y u hK⟩

end YM.OctoberReview
