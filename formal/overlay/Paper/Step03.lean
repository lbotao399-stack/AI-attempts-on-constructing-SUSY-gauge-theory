import Paper.Positivity
import Paper.Haar

/-! # Step 3: the finite functional -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The site `2x+1` of the lattice with twice as many points in each direction. -/
def fineSite {N : ℕ+} (x : Lattice N) : Lattice (N*2) := fun i => ((2*(x i).val+1 : ℕ) : ZMod (N*2 : ℕ+).val)
/-- The link of the fermion: the product of the two gauge links from `2x+1` to `2x+3`. -/
def fermionLinks {N : ℕ+} (U : GaugeField (N*2)) : GaugeField N :=
  fun e => U (fineSite e.1,e.2) * U (fineSite e.1+unitStep e.2,e.2)

/-- The gauge transformation `U(x,i) ↦ t(x) U(x,i) t(x+i)⁻¹`. -/
def gaugeTransform {N : ℕ+} (t : Lattice N → SU2) (U : GaugeField N) : GaugeField N :=
  fun e => t e.1 * U e * (t (e.1+unitStep e.2))⁻¹

section Continuity
variable {N : ℕ+} (cut : Lattice N)
lemma adjoint_continuous : Continuous adjoint := by
  refine continuous_matrix fun a b => ?_
  exact continuous_const.mul (Continuous.matrix_trace (continuous_const.mul
    ((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star)))
lemma hopping_continuous (i) : Continuous fun U : GaugeField N => hopping cut U i := by
  refine continuous_matrix fun p q => ?_
  simp only [hopping,Matrix.of_apply]
  have e : Continuous fun U : GaugeField N => adjoint (U (p.1,i)) p.2.2 q.2.2 :=
    (adjoint_continuous.comp (continuous_apply (p.1,i))).matrix_elem _ _
  split_ifs
  · exact continuous_const.mul (continuous_const.mul e)
  · exact continuous_const.mul (continuous_const.mul e)
  · exact continuous_const
lemma hermitian_continuous : Continuous fun U : GaugeField N => hermitianWilson cut U := by
  unfold hermitianWilson wilson
  refine continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => ?_))
  have h := hopping_continuous (N:=N) cut i
  have a : Continuous fun U : GaugeField N => (1/2:ℝ) • (hopping cut U i+star (hopping cut U i)) :=
    Continuous.const_smul (h.add h.star) (1/2:ℝ)
  have b : Continuous fun U : GaugeField N => (1/2:ℝ) • (hopping cut U i-star (hopping cut U i)) :=
    Continuous.const_smul (h.sub h.star) (1/2:ℝ)
  exact (continuous_const.sub a).add (continuous_const.mul b)
lemma overlap_continuous : ContinuousOn (fun U : GaugeField N => overlap cut U) {U | Regular U} := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  have p : ContinuousOn (fun U : GaugeField N => YM.CF.projector (hermitianWilson cut U)) {U | Regular U} := by
    refine (YM.CF.continuousOn_projector YM.CF.rho_lt YM.CF.rho_pos.le).comp (hermitian_continuous cut).continuousOn ?_
    intro U h
    have s := YM.CF.Lat.band adjointHom U cut (plaq_regular U h)
    rw [hermitian_is] at s
    exact s.good
  have q : ContinuousOn (fun U : GaugeField N => (1/2:ℝ) • ((1:FieldOp N)-onSpin gammaFive)+
      onSpin gammaFive*YM.CF.projector (hermitianWilson cut U)) {U | Regular U} := continuousOn_const.add (continuousOn_const.mul p)
  refine q.congr fun U h => ?_
  dsimp only
  rw [← overlap_is cut U h,overlap_split,hermitian_is]
lemma integral_continuous (m : ℝ) (J : FieldOp N) :
    ContinuousOn (fun U : GaugeField N => gluinoIntegral cut U m J) {U | Regular U} := by
  have a : ContinuousOn (fun U : GaugeField N => (1-m) • overlap cut U) {U | Regular U} :=
    ContinuousOn.const_smul (overlap_continuous cut) (1-m)
  have b : ContinuousOn (fun U : GaugeField N => onSpin chargeConj*massive cut U m+J) {U | Regular U} := by
    unfold massive
    exact (continuousOn_const.mul (continuousOn_const.add a)).add continuousOn_const
  exact ((pfaffian_continuous (pairs N)).comp_continuousOn b).div_const _
lemma regular_closed : IsClosed {U : GaugeField N | Regular U} := by
  simp only [Regular,Set.setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  refine isClosed_le (continuous_norm.comp (Continuous.sub (adjoint_continuous.comp ?_) continuous_const)) continuous_const
  unfold plaquette
  fun_prop
lemma links_continuous : Continuous (fermionLinks (N:=N)) := by unfold fermionLinks; fun_prop
end Continuity

/-- A weight for the gauge field: continuous, nonnegative, gauge invariant, positive at the trivial field, and
zero unless the plaquettes of the fermion links are close to one. The Wilson weight with a plaquette cutoff
is an example. -/
structure Weight (N : ℕ+) where
  /-- The density with respect to the invariant measure. -/
  density : GaugeField (N*2) → ℝ
  continuous : Continuous density
  nonneg : ∀ U, 0 ≤ density U
  regular : ∀ U, density U ≠ 0 → Regular (fermionLinks U)
  invariant : ∀ t U, density (gaugeTransform t U) = density U
  free : 0 < density (trivialField (N*2))

/-- The integral of `F` over the gauge field and the gluino with mass `m` and pair source `J`. -/
noncomputable def functional {N : ℕ+} (w : Weight N) (cut : Lattice N) (m : ℝ) (J : FieldOp N)
    (F : GaugeField (N*2) → ℂ) : ℂ :=
  ∫ U, w.density U * F U * gluinoIntegral cut (fermionLinks U) m J ∂gaugeMeasure (N*2)

lemma links_trivial {N : ℕ+} : fermionLinks (trivialField (N*2))=trivialField N := by
  funext e; simp [fermionLinks,trivialField]
lemma functional_integrable {N : ℕ+} (w : Weight N) (cut : Lattice N) (m : ℝ) (J : FieldOp N) (F : GaugeField (N*2) → ℂ)
    (hF : Continuous F) : Integrable (fun U => w.density U * F U * gluinoIntegral cut (fermionLinks U) m J) (gaugeMeasure (N*2)) := by
  have c : ContinuousOn (fun U : GaugeField (N*2) => (w.density U:ℂ) * F U * gluinoIntegral cut (fermionLinks U) m J) {U | Regular (fermionLinks U)} :=
    ((Complex.continuous_ofReal.comp w.continuous).mul hF).continuousOn.mul
      ((integral_continuous cut m J).comp links_continuous.continuousOn fun _ h => h)
  have i := c.integrableOn_compact (μ:=gaugeMeasure (N*2)) (regular_closed.preimage links_continuous).isCompact
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp i
  intro U hU
  exact w.regular U fun z => hU (by simp [z])

/-- **Step 3.** For every volume, regular gauge field and weight: `C D_m` is antisymmetric; its normalized
Pfaffian is positive for `0 < m ≤ 1` and nonnegative at `m = 0`; the massless partition function is positive;
and the functional with arbitrary pair sources is finite. Since the integrand is a polynomial in the source,
every source coefficient is finite. -/
theorem step03 {N : ℕ+} (cut : Lattice N) (w : Weight N) :
    (∀ U m, Regular U → (onSpin chargeConj * massive cut U m)ᵀ = -(onSpin chargeConj * massive cut U m)) ∧
    (∀ U m, Regular U → 0 < m → m ≤ 1 → 0 < gluinoIntegral cut U m 0) ∧
    (∀ U, Regular U → 0 ≤ gluinoIntegral cut U 0 0) ∧
    0 < functional w cut 0 0 (fun _ => 1) ∧
    ∀ m J F, Continuous F → Integrable (fun U => w.density U * F U * gluinoIntegral cut (fermionLinks U) m J) (gaugeMeasure (N*2)) := by
  refine ⟨fun U m h => massive_skew cut U h m,fun U m h a b => gluino_pos cut U h a b,fun U h => gluino_nonneg cut U h,?_,
    fun m J F hF => functional_integrable w cut m J F hF⟩
  let f : GaugeField (N*2) → ℝ := fun U => w.density U*(gluinoIntegral cut (fermionLinks U) 0 0).re
  have real : ∀ U, (w.density U:ℂ)*1*gluinoIntegral cut (fermionLinks U) 0 0=(f U:ℂ) := by
    intro U
    by_cases h : w.density U=0
    · simp [f,h]
    have := Complex.conj_eq_iff_re.mp (gluino_real cut (fermionLinks U) (w.regular U h) 0)
    simp only [f,mul_one]; rw [Complex.ofReal_mul,this]
  have int : Integrable f (gaugeMeasure (N*2)) := by
    have := (functional_integrable w cut 0 0 (fun _ => 1) continuous_const).re
    refine this.congr (Filter.Eventually.of_forall fun U => ?_)
    change ((w.density U:ℂ)*1*gluinoIntegral cut (fermionLinks U) 0 0).re=f U
    rw [real]; exact Complex.ofReal_re _
  have nn : ∀ U, 0 ≤ f U := fun U => by
    by_cases h : w.density U=0
    · simp [f,h]
    exact mul_nonneg (w.nonneg U) (Complex.le_def.mp (gluino_nonneg cut (fermionLinks U) (w.regular U h))).1
  have pos : 0<∫ U, f U ∂gaugeMeasure (N*2) := by
    rw [integral_pos_iff_support_of_nonneg nn int]
    -- `f` is positive near the trivial field
    have o : IsOpen {U : GaugeField (N*2) | w.density U≠0} := isOpen_ne_fun w.continuous continuous_const
    have t : trivialField (N*2) ∈ {U : GaugeField (N*2) | w.density U≠0} := w.free.ne'
    have sub : {U : GaugeField (N*2) | w.density U≠0} ⊆ {U | Regular (fermionLinks U)} := fun U h => w.regular U h
    have c : ContinuousAt (fun U : GaugeField (N*2) => (gluinoIntegral cut (fermionLinks U) 0 0).re) (trivialField (N*2)) :=
      Complex.continuous_re.continuousAt.comp
        (((integral_continuous cut 0 0).comp links_continuous.continuousOn fun _ h => h).continuousAt
          (Filter.mem_of_superset (o.mem_nhds t) sub))
    have p := c.eventually (lt_mem_nhds (show (0:ℝ)<(gluinoIntegral cut (fermionLinks (trivialField (N*2))) 0 0).re by
      rw [links_trivial]; exact (Complex.lt_def.mp (gluino_free (N:=N) cut)).1))
    have near : Function.support f ∈ nhds (trivialField (N*2)) := by
      filter_upwards [p,o.mem_nhds t] with U a b
      exact mul_ne_zero b (ne_of_gt a)
    exact Measure.measure_pos_of_mem_nhds _ near
  have e : functional w cut 0 0 (fun _ => 1)=((∫ U, f U ∂gaugeMeasure (N*2) : ℝ):ℂ) := by
    unfold functional
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall real)
  rw [e]; exact_mod_cast pos
end Paper
