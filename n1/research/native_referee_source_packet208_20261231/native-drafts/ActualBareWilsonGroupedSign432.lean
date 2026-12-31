import Paper.Functional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Logic.Equiv.Fin.Basic

/-! Literal first target bare spin sign extension, original Paper
fermionLinks is the actual two-link product on fine U; all operations
below are on its MID Wilson matrix and antiperiodic cut. Group the
existing true sign series into k=32768 blocks and cap each complete
12×12 site block by one smooth Hilbert-Schmidt profile. Exact on
actual Regular sector. Source only: quantitative global weighted
path-sum and analytic derivative budgets remain the accepted source
math/row comparison, not a new arbitrary bare operator. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def actualBareMIDCut (N:ℕ+):Paper.Lattice N:=fun _=>((N.val/2:ℕ):ZMod N.val)
def actualBareMIDH (V:Paper.GaugeField N):Paper.FieldOp N:=
  Paper.hermitianWilson (actualBareMIDCut N) V
def actualBareH (U:Paper.GaugeField (N*2)):Paper.FieldOp N:=
  actualBareMIDH (Paper.fermionLinks U)

def actualBareMIDSlack (V:Paper.GaugeField N):Paper.FieldOp N:=
  (1:Paper.FieldOp N)-(1/256:ℝ) • (actualBareMIDH V)^2
def actualBareSlack (U:Paper.GaugeField (N*2)):Paper.FieldOp N:=
  actualBareMIDSlack (Paper.fermionLinks U)

def actualBareSignRho:ℝ:=511/512
def actualBareSignBlockLength:ℕ:=32768
instance : NeZero actualBareSignBlockLength:=⟨by decide⟩

/-- Same actual original Safe band theorem; not a newly postulated
spectral norm. Paper.Regular is supplied by true first hard-two tile
cap of supported fine physical fields. -/
theorem actualBareSafe (U:Paper.GaugeField (N*2))(h:Paper.Regular (Paper.fermionLinks U)):
    Safe (actualBareH U):=by
  have hb:=YM.CF.Lat.band Paper.adjointHom (Paper.fermionLinks U) (actualBareMIDCut N)
    (Paper.plaq_regular (Paper.fermionLinks U) h)
  simpa [actualBareH,actualBareMIDH,Paper.hermitian_is] using hb

theorem actualBareSlackNorm (U:Paper.GaugeField (N*2))(h:Paper.Regular (Paper.fermionLinks U)):
    ‖actualBareSlack U‖≤actualBareSignRho:=
  (actualBareSafe U h).good

abbrev ActualSpinColor:=Fin 4×Fin 3

def actualSiteBlockHSsq (A:Paper.FieldOp N)(x y:Paper.Lattice N):ℝ:=
  ∑a:ActualSpinColor,∑b:ActualSpinColor,‖A (x,a.1,a.2) (y,b.1,b.2)‖^2

theorem actualSiteBlockHSsq_nonnegative (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    0≤actualSiteBlockHSsq A x y:=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

/-- Whole Euclidean operator column ℓ² bound from actual matrix L2
operator norm, then each physical site block has only 12 columns. -/
theorem actualBareColumnSq_le (A:Paper.FieldOp N)(q:Paper.Component N):
    (∑p:Paper.Component N,‖A p q‖^2)≤‖A‖^2:=by
  classical
  let e:EuclideanSpace ℂ (Paper.Component N):=WithLp.toLp 2 (Pi.single q 1)
  have he:‖e‖=1:=by
    rw [EuclideanSpace.norm_eq]
    simp [e,Pi.single,apply_ite]
  have h:=A.l2_opNorm_mulVec e
  rw [he,mul_one] at h
  have hp:=pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at hp
  simpa [e,Matrix.mulVec_single_one] using hp

theorem actualSiteBlockHSsq_le (A:Paper.FieldOp N)(x y:Paper.Lattice N):
    actualSiteBlockHSsq A x y≤12*‖A‖^2:=by
  classical
  unfold actualSiteBlockHSsq
  rw [Finset.sum_comm]
  have hrow (b:ActualSpinColor):
      (∑a:ActualSpinColor,‖A (x,a.1,a.2) (y,b.1,b.2)‖^2)≤‖A‖^2:=by
    let emb:ActualSpinColor↪Paper.Component N:=
      ⟨fun a=>(x,a.1,a.2),fun a b h=>Prod.ext (congrArg (fun p:Paper.Component N=>p.2.1) h)
        (congrArg (fun p:Paper.Component N=>p.2.2) h)⟩
    calc
      _=∑p∈Finset.univ.map emb,‖A p (y,b.1,b.2)‖^2:=by rw [Finset.sum_map];rfl
      _≤∑p:Paper.Component N,‖A p (y,b.1,b.2)‖^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
      _≤_:=actualBareColumnSq_le A (y,b.1,b.2)
  exact (Finset.sum_le_sum (fun b _=>hrow b)).trans_eq (by norm_num [Fintype.card_prod])

/-- Fixed real smooth radial profile, one on [0,1], zero at ≥4.
Uses Mathlib smoothTransition, not a sharp Borel block projection. -/
def actualBareBlockProfile (z:ℝ):ℝ:=Real.smoothTransition ((4-z)/3)

theorem actualBareBlockProfile_one (z:ℝ)(h:z≤1):actualBareBlockProfile z=1:=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem actualBareBlockProfile_zero (z:ℝ)(h:4≤z):actualBareBlockProfile z=0:=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem actualBareBlockProfile_nonneg (z:ℝ):0≤actualBareBlockProfile z:=
  Real.smoothTransition.nonneg _
theorem actualBareBlockProfile_le_one (z:ℝ):actualBareBlockProfile z≤1:=
  Real.smoothTransition.le_one _
theorem actualBareBlockProfile_smooth (j:ℕ∞):ContDiff ℝ j actualBareBlockProfile:=by
  exact Real.smoothTransition.contDiff.comp (by unfold actualBareBlockProfile;fun_prop)

def actualBareBlockScale (k:ℕ):ℝ:=12*actualBareSignRho^(2*k)

def actualCappedMatrixBlocks (k:ℕ)(A:Paper.FieldOp N):Paper.FieldOp N:=
  fun p q=>(actualBareBlockProfile (actualSiteBlockHSsq A p.1 q.1/actualBareBlockScale k):ℂ)*A p q

def actualBareMIDCappedPower (k:ℕ)(V:Paper.GaugeField N):Paper.FieldOp N:=
  actualCappedMatrixBlocks k ((actualBareMIDSlack V)^k)

def actualBareCappedPower (k:ℕ)(U:Paper.GaugeField (N*2)):Paper.FieldOp N:=
  actualBareMIDCappedPower k (Paper.fermionLinks U)

/-- Exact equality of the complete block-capped series input on actual
supported regular physical fields. No hBlock independent assumption. -/
theorem actualBareCappedPower_exact (k:ℕ)(U:Paper.GaugeField (N*2))
    (h:Paper.Regular (Paper.fermionLinks U)):
    actualBareCappedPower k U=(actualBareSlack U)^k:=by
  classical
  have hρ:0<actualBareSignRho:=by norm_num [actualBareSignRho]
  have hA:‖(actualBareSlack U)^k‖≤actualBareSignRho^k:=
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (actualBareSlackNorm U h) _)
  ext p q
  have hs:actualSiteBlockHSsq ((actualBareSlack U)^k) p.1 q.1≤actualBareBlockScale k:=by
    apply (actualSiteBlockHSsq_le _ _ _).trans
    unfold actualBareBlockScale
    rw [show 2*k=k*2 by omega,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by norm_num)
  have hscale:0<actualBareBlockScale k:=by unfold actualBareBlockScale; positivity
  have hr:actualSiteBlockHSsq ((actualBareSlack U)^k) p.1 q.1/actualBareBlockScale k≤1:=(div_le_one hscale).mpr hs
  simp [actualBareCappedPower,actualBareMIDCappedPower,actualCappedMatrixBlocks,
    actualBareSlack,actualBareBlockProfile_one _ hr]

/-- Uniform true site-block cap on arbitrary link arrays, even when
the original regular Wilson gap fails. Each block uses a single
smooth scalar and retains all of its actual numerical entries. -/
theorem actualCappedMatrixBlockCap (k:ℕ)(A:Paper.FieldOp N)(x y:Paper.Lattice N):
    actualSiteBlockHSsq (actualCappedMatrixBlocks k A) x y≤4*actualBareBlockScale k:=by
  let z:=actualSiteBlockHSsq A x y/actualBareBlockScale k
  have hscale:0<actualBareBlockScale k:=by unfold actualBareBlockScale actualBareSignRho;positivity
  have hS:=actualSiteBlockHSsq_nonnegative A x y
  have hχ:=actualBareBlockProfile_nonneg z
  have hχ1:=actualBareBlockProfile_le_one z
  have he:actualSiteBlockHSsq (actualCappedMatrixBlocks k A) x y=
      (actualBareBlockProfile z)^2*actualSiteBlockHSsq A x y:=by
    unfold actualSiteBlockHSsq actualCappedMatrixBlocks
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hχ,mul_pow,Finset.mul_sum]
    rfl
  rw [he]
  by_cases h:4≤z
  · rw [actualBareBlockProfile_zero _ h]
    simp
    positivity
  · have hb:actualSiteBlockHSsq A x y≤4*actualBareBlockScale k:=
      (div_le_iff₀ hscale).mp (le_of_lt (lt_of_not_ge h))
    have hχ2:(actualBareBlockProfile z)^2≤1:=by nlinarith
    exact (mul_le_mul_of_nonneg_right hχ2 hS).trans (by simpa using hb)

/-- Actual existing target local Wilson H supplies the finite bare
MID Slack radius two. This is true for all raw V, not only Regular;
physical hard product is read on both fine half-links afterwards. -/
theorem actualBareMIDSlackStrict (N:ℕ+):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareMIDSlack V) 2:=by
  have hH:=YM.CF.Lat.Hlocal Paper.adjointHom (actualBareMIDCut N)
  have hT:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>
      (1:Paper.FieldOp N)-(1/256:ℝ) • (YM.CF.Lat.frame Paper.adjointHom V (actualBareMIDCut N)).H^2) 2:=
    (YM.CF.Lat.Strict.unit 2).sb ((hH.powers 2).scale (1/256))
  simpa [actualBareMIDSlack,actualBareMIDH,Paper.hermitian_is] using hT

/-- Actual capped k-step block uses complete true k*2 MID local link
reads, and is zero outside that same radius. The scalar block profile
does not enlarge propagation or select a different physical chart. -/
theorem actualBareMIDCappedPowerStrict (N:ℕ+)(k:ℕ):
    YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>actualBareMIDCappedPower k V) (k*2):=by
  have h:YM.CF.Lat.Strict (fun V:Paper.GaugeField N=>(actualBareMIDSlack V)^k) (k*2):=
    (actualBareMIDSlackStrict N).powers k
  constructor
  · intro V p q hd
    unfold actualBareMIDCappedPower actualCappedMatrixBlocks
    rw [h.stops V p q hd,mul_zero]
  · intro p q V V' hloc
    have he:actualSiteBlockHSsq ((actualBareMIDSlack V)^k) p.1 q.1=
        actualSiteBlockHSsq ((actualBareMIDSlack V')^k) p.1 q.1:=by
      unfold actualSiteBlockHSsq
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [h.localU (p.1,a.1,a.2) (q.1,b.1,b.2) V V' hloc]
    unfold actualBareMIDCappedPower actualCappedMatrixBlocks
    rw [he,h.localU p q V V' hloc]

/-- Literal grouped sign extension: finite residual r<k, infinite
powers of the COMPLETE softly capped k-step matrix. Actual c_n is
the existing original SignScalar.c, not a different series. -/
def actualBareGroupedSign (U:Paper.GaugeField (N*2)):Paper.FieldOp N:=
  ((1/16:ℝ) • actualBareH U) *
    (∑' j:ℕ,∑r:Fin actualBareSignBlockLength,
      SignScalar.c (j*actualBareSignBlockLength+r.val) •
        ((actualBareCappedPower actualBareSignBlockLength U)^j *
          (actualBareSlack U)^r.val))

/-- Supported exact sign via absolute original binomial series and
Nat quotient/remainder bijection, no approximation at the actual cap. -/
theorem actualBareGroupedSign_exact (U:Paper.GaugeField (N*2))
    (h:Paper.Regular (Paper.fermionLinks U)):
    actualBareGroupedSign U=cfc Real.sign (actualBareH U):=by
  have hs:=actualBareSafe U h
  have hsum:Summable (rsTerm (actualBareH U)):=
    (rs_sum (hs.good.trans_lt rho_lt)).summable
  let e:= (Nat.divModEquiv actualBareSignBlockLength).symm
  have hpair:Summable (fun p:ℕ×Fin actualBareSignBlockLength=>rsTerm (actualBareH U) (e p)):=
    e.summable_iff.mpr hsum
  have hg:(∑' j:ℕ,∑r:Fin actualBareSignBlockLength,
      rsTerm (actualBareH U) (j*actualBareSignBlockLength+r.val))=rsEval (actualBareH U):=by
    rw [←hpair.tsum_prod' (fun _=>summable_fintype)]
    exact e.tsum_eq _
  unfold actualBareGroupedSign
  rw [actualBareCappedPower_exact _ U h]
  have hf:∀ j (r:Fin actualBareSignBlockLength),
    SignScalar.c (j*actualBareSignBlockLength+r.val) •
       (((actualBareSlack U)^actualBareSignBlockLength)^j*(actualBareSlack U)^r.val)=
      rsTerm (actualBareH U) (j*actualBareSignBlockLength+r.val):=by
    intro j r
    rw [←pow_mul,←pow_add,Nat.mul_comm actualBareSignBlockLength j]
    rfl
  simp_rw [hf]
  rw [hg,←Paper.polarity_is hs]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareCappedPower_exact
#print axioms Step17Source.Occupied.HardTwo.actualBareGroupedSign_exact
