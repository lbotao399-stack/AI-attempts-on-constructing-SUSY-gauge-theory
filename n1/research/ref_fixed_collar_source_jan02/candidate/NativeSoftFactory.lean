import YM.CF.Vp929.Ladder.ReferenceReach
import YM.CF.Vp929.Retag.NativeSoftIdentity
import YM.CF.Vp929.Retag.NativeRegularStart
import YM.CF.Vp929.Ladder.CommonReference
/-! Reference calculation on the whole geometric ladder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate Branch
open scoped Mew
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d h x delay : ℝ} {D C R0 : ℝ → ℝ} {m m' N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {z : ℝ} {P : Prescription R B} {N0 k k' : ℕ} {T : Month x 1 6 2 N0 V W}

open WilsonStartup SplitFlag SplitFlag.SoftStart

/-! Actual startup factory from the fixed-collar scalar arrays.
The numerical ready stage is explicit and can be achieved by increasing
the common initial delay before the Month is selected. -/
def collarReference (U : Grasp V.U B d) (collar : SU.E → ℝ) : Branch.Reference B :=
  fun s β y =>
    (((Wilson.bare β y.1*∏ p : Cell (More (mid s B)),collar (faceValue y.1 p)):ℝ):ℂ) •
      changeM U y.1 babyM

structure FixedReady (c : Clip) (L : Side) (A y : ℝ)
    (b : BudgetPoint) (collar : SU.E → ℝ) : Prop where
  room : ReadyRoom c L y b
  regular : A*Start.book SU.group b (2*y) ≤ dleaf L y/1000
  plateau : ∀ u, SU.group.chord u ≤ b.threshold → collar u = 1

lemma admitted_components (y : ℝ) (hy : Real.exp 1 ≤ y) (z : ℂ)
    (hz : enters y z) : ‖z.re‖ ≤ 2*y ∧ ‖z.im‖ ≤ 2*y := by
  have h0 : 0<y := (Real.exp_pos _).trans_le hy
  have hx : 1≤Real.log y := (Real.le_log_iff_exp_le h0).mpr hy
  have hd : 2 ≤ (1+Real.log y)^30 := by
    apply le_trans (b:=(2:ℝ)^30) (by norm_num)
    gcongr
    linarith
  have hs : strip y ≤ y/2 := by
    unfold strip
    exact div_le_div_of_nonneg_left h0.le (by norm_num) hd
  have hre : 0≤z.re := by linarith [hz.1]
  exact ⟨by rw [Real.norm_of_nonneg hre]; linarith [hz.2.1],
    by rw [Real.norm_eq_abs]; linarith [hz.2.2]⟩

/-- All source assumptions are actual simple cutoff properties and
explicit stage amounts, not supplied Bon/ReferenceStart evidence. -/
theorem fixed_factory_of_ready (w : Walker T J z delay D)
    (collar : SU.E → ℝ) (hc : ∀ u, 0≤collar u ∧ collar u≤1)
    (hg : ∀ g u, collar (g*u*g⁻¹)=collar u) (hm : Measurable collar)
    (hi : ∀ u, collar u⁻¹=collar u) (he : ∀ u, collar (qG u)=collar u)
    (hsupp : ∀ u, collar u ≠ 0 → SU.group.chord u < J.k)
    (A : ℝ) (hA : 0≤A) (o : OriK 6 A) (hdelay : Real.exp 1 ≤ delay)
    (ready : ∀ y≥delay,∀ b, Location.Boot y b → FixedReady K.top.clip R.L A y b collar) :
    ReferenceFactory (T:=T) (J:=J) (q:=q) (h:=h) (D:=D) (z:=z) (delay:=delay)
      (collarReference U collar) := by
  intro m k S hS hmusic
  let y := hat R.L x k
  let p := T.a k
  have hy : delay≤y := w.late.trans (Vale.crown ..)
  have hb := T.boot k
  let B0 : Location.Boot y p := ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2⟩
  let H := ready y hy p B0
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := H.room
  let S0 := (⟨S,T,fixedStart p K.top.clip collar⟩ : Branch W m k x N0)
  have cap (b : ℂ) (hb : enters y b) :
      S0.allCorr h k (S0.start b) ∧ (b.im=0 → (S0.start b).2=0) := by
    have hp : 0≤b.re := by
      have hy0 : 0≤y := (Real.exp_pos _).le.trans (hdelay.trans hy)
      linarith [hb.1]
    have hyB := admitted_components y (hdelay.trans hy) b hb
    have hσ : 3*Timing.M (Real.log y) ≤ b.re * gain p := by
      have hG := gain_pos p
      have hy0 : 0≤y := (Real.exp_pos _).le.trans (hdelay.trans hy)
      have hre : y/4≤b.re := by linarith [hb.1]
      apply h₆.trans
      apply mul_le_mul hre (by linarith) (by positivity) hp
    have ho : OriK p.order A := B0.order.symm ▸ o
    let I := S.last.Q k
    have paid (P : ℂ →L[ℝ] ℝ) (hP : ∀ v, |P v|≤‖v‖) (hy : ‖P b‖≤2*y) :
        Charged p I K.j R.L.val h (dleaf R.L y/1000)
          (regularEntry K.top.clip (P b),forceEntry p K.top.clip collar b P) :=
      fixedComponent_paid p K.top.clip collar hc hg hm hi he h₁ h₂ b hp
        (3*Timing.M (Real.log y)) (Timing.quota (Real.log y)) A (2*y) h
        (dleaf R.L y/1000) hA ho h₃ h₁.direct H.regular hσ h₄ h₅ P hP hy I K.j R.L.val
    refine ⟨⟨paid Complex.reCLM Complex.abs_re_le_norm hyB.1,
        paid Complex.imCLM Complex.abs_im_le_norm hyB.2⟩,?_⟩
    intro h
    have hre : b = (b.re : ℂ) := by apply Complex.ext <;> simp [h]
    rw [hre]
    exact fixedStart_real p K.top.clip collar b.re
  have bon : S0.Bon J q h D delay :=
    ⟨hS,w.late,w.prices,fun i hi=>S.pilot_pays _ hmusic
      (zero_le_one.trans (w.prices x le_rfl).grade) w.width hi,
      cap,fun Z hZ f _ hf=>fixedStart_film p K.top.clip collar Z f hZ hf⟩
  refine ⟨S0.start,bon,⟨hS.isle k,?_⟩⟩
  intro β y hFleet
  unfold startLaw
  let roof := (hS.cape k).paid
  let T' : Roof _ J.k d J.n (S.loom k) := {roof with paid:=fun i=>(roof.paid i).shrink J.hr.le}
  exact fixedStart_density T' (J.gran.trans (hS.cape k).size) p collar H.plateau hsupp h₁ β y hFleet


/-- Eventually dleaf(L,y)=g(L,y)*temp(y) is at least 1/(2y).
We only use the exact native running scale and fixed block ratio. -/
lemma dleaf_linear_lower (L : Side) :
    ∀ᶠ y : ℝ in atTop, (2*y)⁻¹ ≤ dleaf L y := by
  let κ := SU.group.slopeConstant * Real.log L.val
  filter_upwards [eventually_ge_atTop κ,eventually_gt_atTop (1:ℝ),
    (Scales.year SU.group L).eventually_gt_atTop 0] with y hκ hy hs
  have h0 : 0<y := by linarith
  have ht : (Real.sqrt y)⁻¹ ≤ Pressure.temp y := by
    unfold Pressure.temp
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg _))
  have hroot : Real.sqrt (Scales.y SU.group L y) ≤ 2*Real.sqrt y := by
    rw [Real.sqrt_le_left (by positivity)]
    change y+κ≤_
    nlinarith [Real.sq_sqrt h0.le]
  have hg : (2*Real.sqrt y)⁻¹ ≤ Scales.g SU.group L y :=
    inv_anti₀ (Real.sqrt_pos.2 hs) hroot
  have he : (2*y)⁻¹ = (2*Real.sqrt y)⁻¹ * (Real.sqrt y)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt h0.le]
  unfold dleaf
  rw [he]
  exact mul_le_mul hg ht (by positivity) (by positivity)

/-- The fixed orientation constant is absorbed by the native startup
normE=y^(-11/10) relative to the required dleaf/1000. -/
lemma normE_leaf (L : Side) (A : ℝ) (hA : 0≤A) :
    ∀ᶠ y : ℝ in atTop, A*Timing.normE (Real.log y) ≤ dleaf L y/1000 := by
  let C := max A 1
  have hC : 0<C := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [dleaf_linear_lower L,eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (10*Real.log (2000*C))] with y hleaf hy hsmall
  have hExp : Real.exp (-Real.log y/10) ≤ (2000*C)⁻¹ := by
    rw [←Real.exp_neg,←Real.exp_log (show 0<2000*C by positivity)]
    apply Real.exp_le_exp.mpr
    linarith
  have hnorm : Timing.normE (Real.log y) = y⁻¹ * Real.exp (-Real.log y/10) := by
    unfold Timing.normE
    have he : y⁻¹ = Real.exp (-Real.log y) := by rw [Real.exp_neg,Real.exp_log hy]
    rw [he,←Real.exp_add]
    congr 1
    ring
  calc
    A*Timing.normE (Real.log y) ≤ C*Timing.normE (Real.log y) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ C*(y⁻¹*(2000*C)⁻¹) := by rw [hnorm]; gcongr
    _ = (2*y)⁻¹/1000 := by field_simp; ring
    _ ≤ dleaf L y/1000 := by gcongr

/-- Reuse the original Startup Timing.afford estimate with precisely the
native Location.Boot power, order and support exponent. -/
lemma fixed_regular_budget (c : Clip) (L : Side) (A : ℝ) (hA : 0≤A) :
    ∀ᶠ y : ℝ in atTop,∀ b : BudgetPoint,Location.Boot y b →
      A*Start.book SU.group b (2*y) ≤ dleaf L y/1000 := by
  let stage : RG.Stage :=
    {clip:=c,order:=6,power:=2,supportExponent:=1,
     width:=12/c.relaxation+1,paths:=1,drift:=0,columns:=1,
     order_ge:=by norm_num,power_ge:=by norm_num,price_pos:=by norm_num,
     width_pos:=by have := c.radius_pos; positivity,
     paths_pos:=by norm_num,
     slow_selector:=by have hp:=c.radius_pos; field_simp; nlinarith,
     columns_ge:=by norm_num,drift_ge:=by norm_num}
  filter_upwards [Real.tendsto_log_atTop.eventually (Timing.afford SU.group stage),
    normE_leaf L A hA,eventually_gt_atTop (0:ℝ)] with y hbook hnorm hy b hb
  have h := hbook b hb.order hb.power hb.exponent
    (hb.threshold.trans (temp_boot y hy))
  rw [Real.exp_log hy] at h
  exact (mul_le_mul_of_nonneg_left h hA).trans hnorm

/-- Choose one smooth plateau in dimensionless chord squared. -/
def cutoffPlateau (t : ℝ) : ℝ := Real.smoothTransition ((4/3:ℝ)*(1-t))
lemma plateau_smooth : ContDiff ℝ ∞ cutoffPlateau :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
lemma plateau_unit (t : ℝ) : 0 ≤ cutoffPlateau t ∧ cutoffPlateau t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma plateau_zero {t : ℝ} (h : 1≤t) : cutoffPlateau t=0 := by
  apply Real.smoothTransition.zero_of_nonpos; linarith
lemma plateau_one {t : ℝ} (h : t≤1/4) : cutoffPlateau t=1 := by
  apply Real.smoothTransition.one_of_one_le; linarith

/-- Exact uniform ready stage for the fixed cutoff. The absolute r is
chosen once; eventual t(y)≤r/2 ensures the cutoff remains one on every
regular plaquette. No narrower trial polygon is substituted. -/
lemma fixed_ready_eventually (c : Clip) (hc : c.direct ≤ 1) (L : Side)
    (A : ℝ) (hA : 0≤A) (r : ℝ) (hr : 0<r) :
    ∀ᶠ y : ℝ in atTop,∀ b : BudgetPoint,Location.Boot y b →
      FixedReady c L A y b (traceCollar cutoffPlateau r) := by
  filter_upwards [capacity c hc L,fixed_regular_budget c L A hA,
    Real.tendsto_log_atTop.eventually (Timing.shrinking.eventually (ge_mem_nhds (half_pos hr))),
    eventually_gt_atTop (0:ℝ)] with y hroom hreg ht hy b hb
  refine ⟨hroom b hb,hreg b hb,fun u hu=>?_⟩
  have hx : b.threshold≤r/2 := by rw [hb.threshold,temp_boot y hy]; exact ht
  unfold traceCollar
  apply plateau_one
  apply (div_le_iff₀ (sq_pos_of_pos hr)).2
  nlinarith [pow_le_pow_left₀ (SU.group.chord_nonneg u) (hu.trans hx) 2]

/-- Choose a single positive collar radius below the fixed absolute
repair threshold and physical target scale. Then choose one common
initial delay after the actual orientation constant has been obtained.
Every later native Month/Spine factory uses this same collar. -/
theorem fixed_reference_delay (J : Robes N V W) (q : Chi) (h : ℝ)
    (D : ℝ → ℝ) (hc' : K.top.clip.direct≤1) :
    ∃ r e : ℝ, 0<r ∧ r<J.k ∧ r<1/1000 ∧ Real.exp 1≤e ∧
      ∀ {x z : ℝ} {N0 : ℕ} {T : Month x 1 6 2 N0 V W},
        Walker T J z e D →
          ReferenceFactory (T:=T) (J:=J) (q:=q) (h:=h) (D:=D) (z:=z) (delay:=e)
            (collarReference U (traceCollar cutoffPlateau r)) := by
  let r := min J.k (1/1000) / 2
  have hr : 0<r := half_pos (lt_min J.ht (by norm_num))
  have hk : r<J.k := by have v:=min_le_left J.k (1/1000); linarith
  have hp : r<1/1000 := by have v:=min_le_right J.k (1/1000); linarith
  obtain ⟨A,hA,o⟩ := Taxi.ori_u 6
  obtain ⟨e,hready⟩ := eventually_atTop.mp (fixed_ready_eventually K.top.clip hc' R.L A hA r hr)
  let e' := max e (Real.exp 1)
  have he' : Real.exp 1≤e' := le_max_right _ _
  have hc (u : SU.E) : 0≤traceCollar cutoffPlateau r u ∧ traceCollar cutoffPlateau r u≤1 :=
    plateau_unit _
  have hm : Measurable (traceCollar cutoffPlateau r) :=
    (show Continuous (traceCollar cutoffPlateau r) from
      plateau_smooth.continuous.comp (by fun_prop)).measurable
  have hsupp (u : SU.E) (h : traceCollar cutoffPlateau r u ≠0) :
      SU.group.chord u < J.k := by
    have ht : SU.group.chord u < r := by
      by_contra! h'
      apply h
      unfold traceCollar
      apply plateau_zero
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      nlinarith [pow_le_pow_left₀ hr.le h' 2]
    exact ht.trans hk
  refine ⟨r,e',hr,hk,hp,he',fun w=>?_⟩
  exact fixed_factory_of_ready w (traceCollar cutoffPlateau r) hc
    (traceCollar_conj cutoffPlateau r) hm (traceCollar_inv cutoffPlateau r)
    (traceCollar_echo cutoffPlateau r) hsupp A hA o he'
    (fun y hy=>hready y ((le_max_left _ _).trans hy))

end YM.CF.Py.Rate
