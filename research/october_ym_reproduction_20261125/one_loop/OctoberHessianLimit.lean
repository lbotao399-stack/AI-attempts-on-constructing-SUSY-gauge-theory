import OctoberHessianGrid
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import YM.UVExtension.Free.Theater

set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Filter Lattice RG Wilson Exterior Precision Bloch Laurent Stationary
open scoped BigOperators Topology ContDiff

/-- The centered second difference, with the Taylor coefficient normalization. -/
private theorem central_quotient {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ j, t j ≠ 0) :
    Tendsto (fun j => (f (t j) + f (-t j) - 2 * f 0) / (2 * (t j : ℂ)^2))
      atTop (𝓝 (flareY 2 f / 2)) := by
  let R (x : ℝ) := ((x^2)⁻¹ : ℝ) • (f x - taylorWithinEval f 2 Set.univ 0 x)
  have hr : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [R] using taylor_tendsto (x₀:=(0:ℝ)) (n:=2) convex_univ (Set.mem_univ _)
      hf.contDiffOn
  have hneg : Tendsto (fun j => -t j) atTop (𝓝 0) := by simpa using ht.neg
  have polynomial (x : ℝ) : taylorWithinEval f 2 Set.univ 0 x =
      f 0 + (x : ℂ) * deriv f 0 + (x : ℂ)^2 / 2 * flareY 2 f := by
    rw [taylor_within_apply]
    change _ = f 0 + (x : ℂ) * deriv f 0 + (x : ℂ)^2 / 2 * iteratedDeriv 2 f 0
    simp [Finset.sum_range_succ, Nat.factorial, Complex.real_smul]
    left
    ring
  have identity (j) : (f (t j) + f (-t j) - 2*f 0) / (2*(t j : ℂ)^2) =
      (R (t j) + R (-t j))/2 + flareY 2 f/2 := by
    simp only [R, polynomial, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_neg, neg_sq]
    have hne : (t j : ℂ) ≠ 0 := by exact_mod_cast hn j
    field_simp
    ring
  simp_rw [identity]
  simpa using (((hr.comp ht).add (hr.comp hneg)).div_const (2:ℂ)).add_const (flareY 2 f/2)

/-- Past the two-site Nyquist tie, the first pair of physical momenta is exactly
plus and minus 2π/n in the submission's centered lift. -/
private theorem first_momenta (m : Side) (hn : 3 ≤ m.val) :
    mon (step (0:Axis) : Site m) = axes ((2*Real.pi/m.val) • (step (0:Axis) : Track)) ∧
    mon (-(step (0:Axis) : Site m)) = axes ((-(2*Real.pi/m.val)) • (step (0:Axis) : Track)) := by
  have hp : lift (step (0:Axis) : Site m) = (step (0:Axis) : Cover) := by
    apply lift_eq_iff.mpr
    refine ⟨(wrap_step m 0).symm,fun i => ?_⟩
    simp only [step_apply]; split <;> omega
  have hm : lift (-(step (0:Axis) : Site m)) = -(step (0:Axis) : Cover) := by
    apply lift_eq_iff.mpr
    refine ⟨by simp,fun i => ?_⟩
    simp only [Pi.neg_apply,step_apply]; split <;> omega
  constructor <;> funext i <;>
    simp [mon, hp, hm, axes, reciprocal, step_apply, div_eq_mul_inv] <;>
    split <;> push_cast <;> ring

/-- At each varying external momentum, exponentially small internal quadrature
error still vanishes after division by the squared first mesh frequency. -/
private theorem scaled_quadrature {σ K : ℝ} {F : Momentum → Momentum → ℂ}
    (h : Firm σ K (starTrack F)) (m : ℕ → Side)
    (hm : Tendsto (fun j => (m j).val) atTop atTop) (p : ℕ → Track) :
    Tendsto (fun j => (shop (m j) (F (axes (p j))) - stock (F (axes (p j)))) /
      ((2*Real.pi/(m j).val : ℝ) : ℂ)^2) atTop (𝓝 0) := by
  have hσ := h.width_pos
  have hN : Tendsto (fun j => ((m j).val:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have expLimit : Tendsto (fun j => ((m j).val:ℝ)^2 * Real.exp (-(σ/4)*(m j).val))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (σ/4) (by positivity)).comp hN
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
    (show Tendsto (fun j => (royalty σ K/(2*Real.pi)^2) *
      (((m j).val:ℝ)^2 * Real.exp (-(σ/4)*(m j).val))) atTop (𝓝 0) by
      simpa using expLimit.const_mul (royalty σ K/(2*Real.pi)^2))
  have err := (stock_take F h (Work.F07.realStrip σ hσ (axes_real (p j)))).tryout (m j)
  have hpos := side_pos (m j)
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (royalty σ K * Real.exp (-(σ/4)*(m j).val)) /
        (2*Real.pi/(m j).val)^2 := div_le_div_of_nonneg_right err (sq_nonneg _)
    _ = _ := by field_simp

/-- Named only to present the full matrix-element observable in the limit,
including the volume and radian-frequency normalizations. -/
def first_hessian_quotient {G : Gauge} {m : Side} (P : Link G m → ℝ) (b : G.ColorIndex) : ℝ :=
  let i : Loc G 1 := (coord 1,b)
  let response (k : Site m) := beat P 0 2 ![relay (-k) i,relay k i] / (cents m : ℂ)
  ((response (step (0:Axis)) - response 0) / ((2*Real.pi/m.val : ℝ) : ℂ)^2).re

private theorem mesh_central {σ K : ℝ} {F : Momentum → Momentum → ℂ}
    (h : Firm σ K (starTrack F)) (m : ℕ → Side)
    (hm : Tendsto (fun j => (m j).val) atTop atTop) :
    let t := fun j => 2*Real.pi/((m j).val:ℝ)
    let q := fun x : ℝ => axes (x • (step (0:Axis) : Track))
    let B := fun j x => shop (m j) (F (q x))
    Tendsto (fun j => (B j (t j) + B j (-t j) - 2*B j 0) / (2*(t j : ℂ)^2)) atTop
      (𝓝 (flareY 2 (fun x => stock (F (q x)))/2)) := by
  intro t q B
  let f := fun x : ℝ => stock (F (q x))
  have hσ := h.width_pos
  have analytic := fireworks F h (b:=σ/2) (by positivity) (by linarith)
  have smooth : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun x => by
    have ha := analytic.analytic_real (x • (step (0:Axis) : Track))
    exact (ha.comp_of_eq (f:=fun t : ℝ => t • (step (0:Axis) : Track)) (by fun_prop) rfl).contDiffAt
  have ht : Tendsto t atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat (2*Real.pi)).comp hm
  have hn (j) : t j ≠ 0 := by dsimp [t]; positivity
  have limit := central_quotient smooth ht hn
  let E := fun j x => (B j x - f x) / (t j : ℂ)^2
  have err (x : ℕ → ℝ) : Tendsto (fun j => E j (x j)) atTop (𝓝 0) :=
    scaled_quadrature h m hm (fun j => x j • (step (0:Axis) : Track))
  have bias := (((err t).add (err (fun j => -t j))).div_const (2:ℂ)).sub (err (fun _ => 0))
  have total := limit.add bias
  simp only [add_zero, _root_.zero_div, sub_zero] at total
  apply total.congr
  intro j
  dsimp only [E]
  ring

/-- Inner limit for the actual two samples of PoleTest on a supplied row. -/
theorem two_sample_limit {G : Gauge} {σ K μ τ A Λ ε C : ℝ} {F : Award G}
    (simple : G.Simple) (hmass : 0 < μ)
    (joint : ∀ i j, Firm σ K (starTrack (F i j))) (m : ℕ → Side)
    (hm : Tendsto (fun j => (m j).val) atTop atTop) (B : Bed) (p : Clip) (R : PathData G)
    (bounds : R.Bounds p τ A Λ) (attached : Attached B R)
    (floor : ∀ n, Floor B p n ε C) (sworn : ∀ j, Bid.Sworn B (m j) G)
    (record : ∀ j, Awards F (PoleTest p R μ (n:=m j))) (b : G.ColorIndex) :
    Tendsto (fun j => first_hessian_quotient (PoleTest p R μ (n:=m j)) b) atTop
      (𝓝 (alphaPay b (profitable F))) := by
  let i : Loc G 1 := (coord 1,b)
  have H := Complex.continuous_re.continuousAt.tendsto.comp (mesh_central (joint i i) m hm)
  have target : alphaPay b (profitable F) =
      (flareY 2 (fun x : ℝ => stock (F i i (axes (x • step (0:Axis))))) / 2).re := by
    rw [alpha_stock_derivative joint, Complex.div_ofNat_re]
    dsimp only [i]
    ring
  rw [target]
  apply H.congr'
  filter_upwards [hm.eventually_ge_atTop 3] with j hj
  let k : Site (m j) := step (0:Axis)
  have pos := (first_momenta (m j) hj).1
  have neg := (first_momenta (m j) hj).2
  have eqn (v : Site (m j)) := hessian_sample (record j) i v
  have symm := pole_opposite_sample (m:=m j) simple bounds (floor _) attached (sworn j) hmass i k
  dsimp only [Function.comp_apply, first_hessian_quotient]
  change _ = ((beat _ 0 2 ![relay (-k) i,relay k i] / (cents (m j):ℂ) -
    beat _ 0 2 ![relay (-(0:Site (m j))) i,relay 0 i] / (cents (m j):ℂ)) / _).re
  simp only [← pos, ← neg, zero_smul, axes_origin, ← mon_zero (n:=m j)]
  change ((shop (m j) (F i i (mon k)) + shop (m j) (F i i (mon (-k))) -
    2*shop (m j) (F i i (mon 0))) / _).re = _
  rw [← eqn k, ← eqn (-k), ← eqn 0, neg_neg, symm]
  congr 1
  ring

/-- For a fixed bed, admissibility is Bid.Sworn. One cofinal sequence prevents
a vacuous limit. One joint symbol then records every admissible side, and one
threshold works for all colors at any prescribed tolerance. -/
theorem cofinal_hessian_limit (G : Gauge) (simple : G.Simple)
    (σ ε C Z τ A : ℝ) (hs : 0 < σ) (he : 0 < ε) (hC : 0 ≤ C)
    (hZ : 0 ≤ Z) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : Side) (B : Bed) (p : Clip) (R : PathData G) (Λ : ℝ),
      R.Bounds p τ A Λ → Attached B R → B.metric.strip σ C → p.direct ≤ Z →
      (∀ n, Floor B p n ε C) → ∀ (s : ℕ → Side),
      Tendsto (fun j => (s j).val) atTop atTop → (∀ j, Bid.Sworn B (s j) G) →
      ∃ (F : Award G) (z K : ℝ), 0 < z ∧ 0 ≤ K ∧
        (∀ i j, Firm z K (starTrack (F i j))) ∧
        (∀ n, Bid.Sworn B n G → Awards F (PoleTest p R (inch L) (n:=n))) ∧
        (∀ b, |alphaPay b (profitable F) + G.slopeConstant * Real.log L.val| ≤ D) ∧
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : Side, N ≤ n.val → Bid.Sworn B n G →
          ∀ b, |first_hessian_quotient (PoleTest p R (inch L) (n:=n)) b -
                alphaPay b (profitable F)| < δ := by
  classical
  obtain ⟨D,hD,supply⟩ := common_hessian_supplier G simple σ ε C Z τ A hs he hC hZ hτ hA
  refine ⟨D,hD,?_⟩
  intro L B p R Λ bounds attached metric direct floor s grows admitted
  let enumerate (j : ℕ) : Side := ⟨j+1,by omega⟩
  let m (j : ℕ) : Side := if Bid.Sworn B (enumerate j) G then enumerate j else s j
  have sworn (j) : Bid.Sworn B (m j) G := by
    dsimp only [m]; split <;> simp_all
  have hm : Tendsto (fun j => (m j).val) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k, grows.eventually_ge_atTop k] with j hj hsj
    dsimp only [m]
    split
    · change k ≤ j+1; omega
    · exact hsj
  have covers (n : Side) (ok : Bid.Sworn B n G) : m (n.val-1) = n := by
    have hn : enumerate (n.val-1) = n := by
      apply Subtype.ext
      change n.val - 1 + 1 = n.val
      exact Nat.sub_add_cancel n.property
    simp [m,hn,ok]
  obtain ⟨F,z,K,hz,hK,joint,records,logBound⟩ :=
    supply L m hm B p R Λ bounds attached metric direct floor sworn
  refine ⟨F,z,K,hz,hK,joint,?_,logBound,?_⟩
  · intro n ok
    exact (congrArg (fun v : Side => Awards F (PoleTest p R (inch L) (n:=v)))
      (covers n ok)).mp (records (n.val-1))
  intro δ hδ
  have tail (b : G.ColorIndex) := (Metric.tendsto_atTop.mp
    (two_sample_limit simple (inch_pos L) joint m hm B p R bounds attached floor sworn records b)) δ hδ
  choose cutoff close using tail
  refine ⟨Finset.univ.sup cutoff + 1,?_⟩
  intro n hn ok b
  have hb : cutoff b ≤ Finset.univ.sup cutoff := Finset.le_sup (Finset.mem_univ b)
  have hindex : cutoff b ≤ n.val-1 := by omega
  exact (congrArg (fun v : Side =>
    dist (first_hessian_quotient (PoleTest p R (inch L) (n:=v)) b)
      (alphaPay b (profitable F)) < δ) (covers n ok)).mp (close b (n.val-1) hindex)

#print axioms two_sample_limit
#print axioms cofinal_hessian_limit

/-- The original free-block supplier and Wilson startup construction supply the
bed and the path record. On the top history the diagonal is the identity at
every period. The same record therefore has the Wilson action jets through
degree four, and the finite Hessians have a full inner limit over all sides. -/
theorem wilson_startup_hessian_limit (G : Gauge) (simple : G.Simple)
    (k l : ℝ) (hk : 0 < k) (hl : 0 ≤ l) (j : ℕ) (hj : 4 ≤ j) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 ≤ D ∧ ∀ p : Clip, p.direct ≤ γ →
      ∃ (B : Bed) (R : PathData G), Next.Free.Defined k l (Next.Free.Train.top j) B ∧
      Attached B R ∧ (∀ n : Side, ∀ d : ℕ, d ≤ 4 →
        SameJet d (fun x => mainTerm p R (represent (x : fieldDir G n 1)))
          (fun x => Wilson.energy (represent x))) ∧
      ∀ L : Side, ∃ α : G.ColorIndex → ℝ,
        (∀ b, |α b + G.slopeConstant * Real.log L.val| ≤ D) ∧
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : Side, N ≤ n.val →
          ∀ b, |first_hessian_quotient (PoleTest p R (inch L) (n:=n)) b - α b| < δ := by
  obtain ⟨γ,σ,ε,C,hγ,hs,he,hC,bed⟩ := Next.Free.strong_bed k l hk hl hj
  obtain ⟨τ,A,hτ,_,hA,path⟩ := launch G σ C γ hs hγ.le
  let cap := max A (rowPrice σ C)
  obtain ⟨D,hD,limit⟩ := cofinal_hessian_limit G simple σ ε C γ τ cap hs he hC.le
    hγ.le hτ (hA.trans (le_max_left ..))
  refine ⟨γ,D,hγ,hD,?_⟩
  intro p direct
  obtain ⟨B,defined,_,covered,floor,sworn,top⟩ := bed p direct (Next.Free.Train.top j)
  obtain ⟨R,_,attached,_,bounds,jets⟩ := path walent walentes p B ε C direct
    covered.2.2.2.1 floor (fun i => sworn (walent i) G) (fun i => top rfl (walent i))
  refine ⟨B,R,defined,attached,?_,?_⟩
  · intro n d hd
    have hv : walent (n.val - 1) = n := by
      apply Subtype.ext
      change n.val - 1 + 1 = n.val
      exact Nat.sub_add_cancel n.property
    exact (congrArg (fun v : Side => SameJet d
      (fun x => mainTerm p R (represent (x : fieldDir G v 1)))
      (fun x => Wilson.energy (represent x))) hv).mp (jets (n.val-1) d hd)
  intro L
  obtain ⟨F,_,_,_,_,_,_,logBound,converges⟩ := limit L B p R 0
    (bounds τ cap 0 hτ le_rfl (le_max_left ..) (le_max_right ..) le_rfl)
    attached covered.2.1 direct floor walent walentes (fun i => sworn (walent i) G)
  refine ⟨fun b => alphaPay b (profitable F),logBound,?_⟩
  intro δ hδ
  obtain ⟨N,after⟩ := converges δ hδ
  exact ⟨N,fun n hn => after n hn (sworn n G)⟩

#print axioms wilson_startup_hessian_limit

/-- A single Wilson startup record is chosen before the block size. Every
schedule eventually above the period threshold has the same logarithmic
coefficient, even when the measured unit color changes with the block. -/
theorem wilson_hessian_running (G : Gauge) (simple : G.Simple)
    (k l : ℝ) (hk : 0 < k) (hl : 0 ≤ l) (j : ℕ) (hj : 4 ≤ j) :
    ∃ γ : ℝ, 0 < γ ∧ (∃ p : Clip, p.direct ≤ γ) ∧
      ∀ p : Clip, p.direct ≤ γ → ∃ (B : Bed) (R : PathData G),
      Next.Free.Defined k l (Next.Free.Train.top j) B ∧ Attached B R ∧
      (∀ n : Side, ∀ d : ℕ, d ≤ 4 →
        SameJet d (fun x => mainTerm p R (represent (x : fieldDir G n 1)))
          (fun x => Wilson.energy (represent x))) ∧
      ∃ N : Side → ℕ, (∀ L, L.val ≤ N L) ∧
        ∀ (L n : ℕ → Side) (b : ℕ → G.ColorIndex),
          Tendsto (fun i => (L i).val) atTop atTop →
          (∀ᶠ i in atTop, N (L i) ≤ (n i).val) →
          Tendsto (fun i => first_hessian_quotient (PoleTest p R (inch (L i)) (n:=n i)) (b i) /
            Real.log (L i).val) atTop (𝓝 (-G.slopeConstant)) := by
  classical
  obtain ⟨γ,D,hγ,_,startup⟩ := wilson_startup_hessian_limit G simple k l hk hl j hj
  refine ⟨γ,hγ,?_,?_⟩
  · exact ⟨⟨γ/2,γ/64,1,by positivity,by positivity,by linarith,zero_lt_one⟩,by dsimp; linarith⟩
  intro p direct
  obtain ⟨B,R,defined,attached,jets,rows⟩ := startup p direct
  refine ⟨B,R,defined,attached,jets,?_⟩
  have bound (L : Side) : ∃ M : ℕ, ∀ n : Side, M ≤ n.val → ∀ b,
      |first_hessian_quotient (PoleTest p R (inch L) (n:=n)) b +
        G.slopeConstant * Real.log L.val| ≤ 1+D := by
    obtain ⟨α,logBound,inner⟩ := rows L
    obtain ⟨M,after⟩ := inner 1 zero_lt_one
    refine ⟨M,?_⟩
    intro n hn b
    have triangle := abs_add_le (first_hessian_quotient (PoleTest p R (inch L) (n:=n)) b - α b)
      (α b + G.slopeConstant * Real.log L.val)
    rw [← add_assoc, sub_add_cancel] at triangle
    exact triangle.trans (add_le_add (after n hn b).le (logBound b))
  choose M after using bound
  refine ⟨fun L => max L.val (M L),fun _ => le_max_left ..,?_⟩
  intro L n b hL period
  have grows : Tendsto (fun i => ((L i).val:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have log_grows := Real.tendsto_log_atTop.comp grows
  have majorant : Tendsto (fun i => (1+D)/Real.log (L i).val) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_grows
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ majorant
  filter_upwards [period, log_grows.eventually_gt_atTop 0] with i hi hpos
  change 0 < Real.log (L i).val at hpos
  have hb := after (L i) (n i) ((le_max_right ..).trans hi) (b i)
  let x := first_hessian_quotient (PoleTest p R (inch (L i)) (n:=n i)) (b i)
  change ‖x / Real.log (L i).val - -G.slopeConstant‖ ≤ _
  rw [Real.norm_eq_abs, sub_neg_eq_add, div_add' _ _ _ hpos.ne']
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hb hpos.le

#print axioms wilson_hessian_running
end YM.OctoberShell
