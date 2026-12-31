import Recon.Proof.HeatCalculus

/-! Actual old same-law cone spectral calculus: every finite
moment of a translated positive heat factor has the factorial
operator bound. This is the literal PoincareRep.Symbol, Band.mom,
and symbol-norm estimate of the established lower family, then
transported by the common lower-to-high isometry. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open GoT GoT.Theory Complex MeasureTheory
open scoped Topology BigOperators
noncomputable section

def actualResidualTest (κ : ℝ→Test) (ε : ℝ) (a : E4) : Test :=
  SchwartzMap.compSubConstCLM ℂ a (κ ε)

def actualMomentList : List (Fin 4)→Test→Test
  | [],f=>f
  | μ::l,f=>Band.mom μ (actualMomentList l f)

theorem actualMomentSymbol (l : List (Fin 4)) (f : Test) (p : E4) :
    PoincareRep.symbol (actualMomentList l f) p =
      (l.map fun μ=>(p μ:ℂ)).prod * PoincareRep.symbol f p := by
  induction l with
  | nil => simp [actualMomentList]
  | cons μ l ih =>
    simp only [actualMomentList,Band.symbol_mom,ih,List.map_cons,List.prod_cons,mul_assoc]

/-- Actual translated positive-heat symbol on the old physical
cone. The time coordinate is OLD 0; the exact target frame
transport has been proved separately. -/
theorem actualResidualSymbol {κ : ℝ→Test} (hκ : Recon.IsHeat κ)
    (ε : ℝ) (hε : 0<ε) (a p : E4) (hp : p∈forwardCone) :
    PoincareRep.symbol (actualResidualTest κ ε a) p =
      Complex.exp (I*((a 0*p 0-∑ i : Fin 3,a i.succ*p i.succ:ℝ):ℂ)) *
      Complex.exp (-(ε*p 0:ℝ)) := by
  obtain ⟨β,h1,h2⟩ := hκ
  rw [actualResidualTest,Recon.symbol_tr,h2 _ hε,h1 _ hp,one_mul]

theorem actualConeMomentProduct (l : List (Fin 4)) (p : E4) (hp : p∈forwardCone) :
    ‖(l.map fun μ=>(p μ:ℂ)).prod‖≤(p 0)^l.length := by
  induction l with
  | nil => simp
  | cons μ l ih =>
    rw [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
    have hμ : ‖(p μ:ℂ)‖≤p 0 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact Band.abs_le_of_cone hp μ
    calc
      _ ≤ p 0*(p 0)^l.length :=
        mul_le_mul hμ ih (norm_nonneg _) hp.1
      _ = _ := by ring

/-- Exact exponential moment estimate for all finite derivative
orders, not only the first/second heat derivative. -/
theorem actualExpMomentCap (m : ℕ) (ε q : ℝ)
    (he : 0<ε) (hq : 0≤q) :
    q^m*Real.exp (-(ε*q)) ≤ m.factorial/(ε^m) := by
  have h := Real.pow_div_factorial_le_exp (ε*q) (by positivity) m
  have hfac : 0<(m.factorial:ℝ) := by positivity
  have hepow : 0<ε^m := pow_pos he _
  have hExp : 0<Real.exp (ε*q) := Real.exp_pos _
  have hb := (div_le_iff₀ hfac).mp h
  rw [mul_pow] at hb
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ hExp hepow).2
  convert hb using 1 <;> ring

/-- Literal operator norm bound for finite actual spectral
moments at any translation and positive heat gap. -/
theorem actualResidualMomentNorm
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→Test} (hκ : Recon.IsHeat κ)
    (ε : ℝ) (hε : 0<ε) (a : E4) (l : List (Fin 4)) :
    ‖Band.smear U (actualMomentList l (actualResidualTest κ ε a))‖≤
      l.length.factorial / ε^l.length := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp _ _
  intro p hp
  rw [actualMomentSymbol,actualResidualSymbol hκ ε hε a p hp,norm_mul,norm_mul,
    Complex.norm_exp,Complex.norm_exp]
  have hreal : (I*((a 0*p 0-∑ i : Fin 3,a i.succ*p i.succ:ℝ):ℂ)).re=0 := by simp
  rw [hreal,Real.exp_zero,one_mul]
  simp only [Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_right (actualConeMomentProduct l p hp) (Real.exp_pos _).le).trans ?_
  exact actualExpMomentCap l.length ε (p 0) hε hp.1

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualMomentSymbol
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualResidualMomentNorm

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open Complex
open scoped BigOperators
noncomputable section

/-- Uniform second-order symbol remainder on a positive residual
gap, after any fixed number m of actual momentum derivatives.
The displacement price r controls both heat-time and spatial
increments using |p_mu|≤p_0. This estimates operator derivatives
through the same physical cone symbol norm bound. -/
theorem actualSpectralTaylorRemainder
    (m : ℕ) (δ q r : ℝ) (P z w : ℂ)
    (hδ : 0<δ) (hq : 0≤q) (hr : 0≤r) (hsmall : r≤δ/2)
    (hP : ‖P‖≤q^m) (hz : z.re≤ -(δ*q))
    (hw : ‖w‖≤r*q) :
    ‖P*(Complex.exp (z+w)-Complex.exp z-w*Complex.exp z)‖ ≤
      r^2*((m+2).factorial / (δ/2)^(m+2)) := by
  have hfac := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    Nat.factorial,Nat.cast_one,div_one,zero_add,mul_one,←sub_sub] at hfac
  have he : Complex.exp (z+w)-Complex.exp z-w*Complex.exp z =
      (Complex.exp w-1-w)*Complex.exp z := by
    rw [Complex.exp_add]
    ring
  have hqexp : ‖w‖+z.re≤ -(δ/2*q) := by
    have hmul := mul_le_mul_of_nonneg_right hsmall hq
    linarith
  rw [he,norm_mul,norm_mul,Complex.norm_exp]
  calc
    _ ≤ q^m*(‖w‖^2*Real.exp ‖w‖*Real.exp z.re) := by
      gcongr
      exact hfac
    _ = q^m*(‖w‖^2*Real.exp (‖w‖+z.re)) := by rw [Real.exp_add]; ring
    _ ≤ q^m*((r*q)^2*Real.exp (-(δ/2*q))) := by
      gcongr
      exact Real.exp_le_exp.mpr hqexp
    _ = r^2*(q^(m+2)*Real.exp (-(δ/2*q))) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (actualExpMomentCap (m+2) (δ/2) q
      (by positivity) hq) (sq_nonneg _)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualSpectralTaylorRemainder

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open GoT GoT.Theory Complex MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- Old time index 0 and spatial sign are exact in the original
physical spectral convention. -/
def actualResidualExponent (ε : ℝ) (a p : E4) : ℂ :=
  -(ε*p 0:ℝ)+I*((a 0*p 0-a 1*p 1-a 2*p 2-a 3*p 3:ℝ):ℂ)

def actualResidualPrice (d : ℝ) (b : E4) : ℝ :=
  |d|+|b 0|+|b 1|+|b 2|+|b 3|

theorem actualResidualExponentAdd (ε d : ℝ) (a b p : E4) :
    actualResidualExponent (ε+d) (a+b) p =
      actualResidualExponent ε a p+actualResidualExponent d b p := by
  simp [actualResidualExponent,PiLp.add_apply]
  push_cast
  ring

theorem actualResidualExponentRe (ε : ℝ) (a p : E4) :
    (actualResidualExponent ε a p).re= -(ε*p 0) := by simp [actualResidualExponent]

theorem actualResidualIncrementBound (d : ℝ) (b p : E4)
    (hp : p∈forwardCone) :
    ‖actualResidualExponent d b p‖≤actualResidualPrice d b*p 0 := by
  have h0 := Band.abs_le_of_cone hp (0:Fin 4)
  have h1 := Band.abs_le_of_cone hp (1:Fin 4)
  have h2 := Band.abs_le_of_cone hp (2:Fin 4)
  have h3 := Band.abs_le_of_cone hp (3:Fin 4)
  unfold actualResidualExponent actualResidualPrice
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,abs_neg,abs_mul]
  have h : |b 0*p 0-b 1*p 1-b 2*p 2-b 3*p 3| ≤
      |b 0|*|p 0|+|b 1|*|p 1|+|b 2|*|p 2|+|b 3|*|p 3| := by
    calc
      _ ≤ |b 0*p 0-b 1*p 1-b 2*p 2|+|b 3*p 3| := abs_sub _ _
      _ ≤ (|b 0*p 0-b 1*p 1|+|b 2*p 2|)+|b 3*p 3| := by
        gcongr
        exact abs_sub _ _
      _ ≤ ((|b 0*p 0|+|b 1*p 1|)+|b 2*p 2|)+|b 3*p 3| := by
        gcongr
        exact abs_sub _ _
      _ = _ := by simp only [abs_mul]
  calc
    _ ≤ |d|*|p 0|+(|b 0|*|p 0|+|b 1|*|p 1|+|b 2|*|p 2|+|b 3|*|p 3|) :=
      add_le_add_left h _
    _ ≤ |d|*p 0+(|b 0|*p 0+|b 1|*p 0+|b 2|*p 0+|b 3|*p 0) := by gcongr
    _ = _ := by ring

def actualResidualMomentTest (κ : ℝ→Test) (l : List (Fin 4))
    (ε : ℝ) (a : E4) : Test := actualMomentList l (actualResidualTest κ ε a)

theorem actualResidualMomentTestSymbol {κ : ℝ→Test} (hκ : Recon.IsHeat κ)
    (l : List (Fin 4)) (ε : ℝ) (he : 0<ε) (a p : E4)
    (hp : p∈forwardCone) :
    PoincareRep.symbol (actualResidualMomentTest κ l ε a) p =
      (l.map fun μ=>(p μ:ℂ)).prod * Complex.exp (actualResidualExponent ε a p) := by
  rw [actualResidualMomentTest,actualMomentSymbol,actualResidualSymbol hκ ε he a p hp,
    ←Complex.exp_add]
  congr 2
  unfold actualResidualExponent
  simp [Fin.sum_univ_three]
  push_cast
  ring

/-- The exact derivative test is a finite sum of the physical
moment tests; this is the old joint translation derivative,
not a formal derivative of arbitrary spectral projectors. -/
def actualResidualDerivativeTest (κ : ℝ→Test) (l : List (Fin 4))
    (ε : ℝ) (a : E4) (d : ℝ) (b : E4) : Test :=
  ((-d:ℂ)+I*(b 0:ℂ)) • actualResidualMomentTest κ (0::l) ε a -
  (I*(b 1:ℂ)) • actualResidualMomentTest κ (1::l) ε a -
  (I*(b 2:ℂ)) • actualResidualMomentTest κ (2::l) ε a -
  (I*(b 3:ℂ)) • actualResidualMomentTest κ (3::l) ε a

theorem actualResidualDerivativeSymbol {κ : ℝ→Test} (hκ : Recon.IsHeat κ)
    (l : List (Fin 4)) (ε : ℝ) (he : 0<ε) (a p : E4)
    (hp : p∈forwardCone) (d : ℝ) (b : E4) :
    PoincareRep.symbol (actualResidualDerivativeTest κ l ε a d b) p =
      (l.map fun μ=>(p μ:ℂ)).prod *
        (actualResidualExponent d b p*Complex.exp (actualResidualExponent ε a p)) := by
  unfold actualResidualDerivativeTest
  simp only [Band.symbol_sub,Recon.Heat.symbol_smul,
    actualResidualMomentTestSymbol hκ _ ε he a p hp,List.map_cons,List.prod_cons]
  unfold actualResidualExponent
  push_cast
  ring

/-- Actual spectral smearing operator second-order remainder
for ALL finite moment lists and joint residual heat/space
increments, uniform in the old cone. -/
theorem actualResidualTaylorOperatorBound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→Test} (hκ : Recon.IsHeat κ) (l : List (Fin 4))
    (ε : ℝ) (he : 0<ε) (a : E4) (d : ℝ) (b : E4)
    (he' : 0<ε+d) (hsmall : actualResidualPrice d b≤ε/2) :
    ‖Band.smear U
       (actualResidualMomentTest κ l (ε+d) (a+b) -
        actualResidualMomentTest κ l ε a -
        actualResidualDerivativeTest κ l ε a d b)‖ ≤
      (actualResidualPrice d b)^2 *
        ((l.length+2).factorial/(ε/2)^(l.length+2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  refine GoT.Proof.SymbolBound H U forwardCone Band.isClosed_forwardCone sp _ _ (fun p hp=>?_) v
  rw [Band.symbol_sub,Band.symbol_sub,
    actualResidualMomentTestSymbol hκ l _ he' _ p hp,
    actualResidualMomentTestSymbol hκ l _ he _ p hp,
    actualResidualDerivativeSymbol hκ l _ he _ p hp,
    actualResidualExponentAdd]
  rw [←mul_sub,←mul_sub]
  exact actualSpectralTaylorRemainder l.length ε (p 0) (actualResidualPrice d b)
    _ _ _ he hp.1 (by unfold actualResidualPrice; positivity) hsmall
    (actualConeMomentProduct l p hp)
    (le_of_eq (actualResidualExponentRe ε a p))
    (actualResidualIncrementBound d b p hp)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualResidualTaylorOperatorBound

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open GoT GoT.Theory Complex MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def actualResidualOperator (U : PoincareRep H) (κ : ℝ→Test)
    (l : List (Fin 4)) (z : ℝ×E4) : H→L[ℂ] H :=
  Band.smear U (actualResidualMomentTest κ l z.1 z.2)

def actualDirectionCLM (i : Fin 4) : (ℝ×E4)→L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ E4)

/-- The literal real Fréchet derivative map of the actual
positive-residual spectral factor. The four translation signs
match the old symbol; time damping is separate. -/
def actualResidualDifferential (U : PoincareRep H) (κ : ℝ→Test)
    (l : List (Fin 4)) (z : ℝ×E4) : (ℝ×E4)→L[ℝ] (H→L[ℂ] H) :=
  (ContinuousLinearMap.fst ℝ ℝ E4).smulRight
      (-actualResidualOperator U κ (0::l) z) +
  (actualDirectionCLM 0).smulRight (I • actualResidualOperator U κ (0::l) z) -
  (actualDirectionCLM 1).smulRight (I • actualResidualOperator U κ (1::l) z) -
  (actualDirectionCLM 2).smulRight (I • actualResidualOperator U κ (2::l) z) -
  (actualDirectionCLM 3).smulRight (I • actualResidualOperator U κ (3::l) z)

theorem actualDifferentialTest (U : PoincareRep H) (κ : ℝ→Test)
    (l : List (Fin 4)) (z h : ℝ×E4) :
    actualResidualDifferential U κ l z h =
      Band.smear U (actualResidualDerivativeTest κ l z.1 z.2 h.1 h.2) := by
  ext v
  simp only [actualResidualDifferential,actualDirectionCLM,actualResidualOperator,
    actualResidualDerivativeTest,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fst_apply,ContinuousLinearMap.snd_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    Band.smear_sub,Band.smear_smul,add_smul,smul_neg,neg_smul,smul_smul,
    ←Complex.coe_smul]
  rfl

theorem actualResidualPriceNorm (h : ℝ×E4) :
    actualResidualPrice h.1 h.2 ≤ 5*‖h‖ := by
  have h0 : |h.1|≤‖h‖ := norm_fst_le h
  have hi (i : Fin 4) : |h.2 i|≤‖h‖ :=
    (PiLp.norm_apply_le h.2 i).trans (norm_snd_le h)
  unfold actualResidualPrice
  linarith [hi 0,hi 1,hi 2,hi 3]

/-- Actual first derivative in all real heat/time/spatial
coordinates at once, valid for EVERY finite extra momentum
moment list. Thus induction in derivative order is available
with no new uniform-in-m constant needed. -/
theorem actualResidualHasFDerivAt
    (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→Test} (hκ : Recon.IsHeat κ) (l : List (Fin 4))
    (z : ℝ×E4) (hz : 0<z.1) :
    HasFDerivAt (actualResidualOperator U κ l)
      (actualResidualDifferential U κ l z) z := by
  let M := (l.length+2).factorial / (z.1/2 : ℝ)^(l.length+2)
  have hM : 0≤M := by dsimp [M]; positivity
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO
    (g:=fun x=>‖x-z‖^2) (Asymptotics.IsBigO.of_bound (25*M) ?_)
    (Asymptotics.isLittleO_pow_sub_sub z one_lt_two)
  filter_upwards [Metric.ball_mem_nhds z (by positivity : 0<z.1/10)] with x hx
  rw [Metric.mem_ball,dist_eq_norm] at hx
  let h := x-z
  have hr : actualResidualPrice h.1 h.2≤5*‖h‖ := actualResidualPriceNorm h
  have hs : actualResidualPrice h.1 h.2≤z.1/2 := by
    have ht : ‖h‖<z.1/10 := hx
    linarith
  have he' : 0<z.1+h.1 := by
    have hh : |h.1|≤‖h‖ := norm_fst_le h
    have ht : ‖h‖<z.1/10 := hx
    linarith [neg_abs_le h.1]
  have heq : z+h=x := by dsimp [h]; abel
  have hb := actualResidualTaylorOperatorBound U sp hκ l z.1 hz z.2 h.1 h.2 he' hs
  have hdiff : actualResidualOperator U κ l x -
      actualResidualOperator U κ l z - actualResidualDifferential U κ l z (x-z) =
    Band.smear U (actualResidualMomentTest κ l (z.1+h.1) (z.2+h.2) -
      actualResidualMomentTest κ l z.1 z.2 -
      actualResidualDerivativeTest κ l z.1 z.2 h.1 h.2) := by
    ext v
    rw [actualDifferentialTest]
    simp only [actualResidualOperator,ContinuousLinearMap.sub_apply,Band.smear_sub]
    have h1 : z.1+h.1=x.1 := congrArg Prod.fst heq
    have h2 : z.2+h.2=x.2 := congrArg Prod.snd heq
    rw [h1,h2]
    rfl
  rw [hdiff]
  calc
    _ ≤ (actualResidualPrice h.1 h.2)^2*M := hb
    _ ≤ (5*‖h‖)^2*M := by gcongr
    _ = (25*M)*‖x-z‖^2 := by dsimp only [h]; ring

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualResidualHasFDerivAt

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
open GoT GoT.Theory Complex
open scoped Topology ContDiff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every actual residual factor is C∞ in all real positive-gap
and translation variables. Induction closes because the
explicit derivative uses only one more momentum letter; the
Taylor estimate is available for each finite list. -/
theorem actualResidualOperatorSmooth
    (U : PoincareRep H) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→Test} (hκ : Recon.IsHeat κ) (l : List (Fin 4)) :
    ContDiffOn ℝ ∞ (actualResidualOperator U κ l) {z : ℝ×E4 | 0<z.1} := by
  let s : Set (ℝ×E4) := {z | 0<z.1}
  have hs : IsOpen s := isOpen_lt continuous_const continuous_fst
  have hAll : ∀ n : ℕ,∀ l : List (Fin 4),ContDiffOn ℝ n (actualResidualOperator U κ l) s := by
    intro n
    induction n with
    | zero =>
      intro l
      apply contDiffOn_zero.2
      intro z hz
      exact (actualResidualHasFDerivAt U sp hκ l z hz).continuousAt.continuousWithinAt
    | succ n ih =>
      intro l
      rw [Nat.cast_succ]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn).2
      refine ⟨by simp,actualResidualDifferential U κ l,?_,?_⟩
      · have lift (c : (ℝ×E4)→L[ℝ] ℝ) (f : (ℝ×E4)→(H→L[ℂ] H))
            (hf : ContDiffOn ℝ n f s) :
            ContDiffOn ℝ n (fun z=>c.smulRight (f z)) s := by
          exact (ContinuousLinearMap.smulRightL ℝ (ℝ×E4) (H→L[ℂ] H) c).contDiff.comp_contDiffOn hf
        have h0 := lift (ContinuousLinearMap.fst ℝ ℝ E4) _ (ih (0::l)).neg
        have h1 := lift (actualDirectionCLM 0) _ ((ih (0::l)).const_smul I)
        have h2 := lift (actualDirectionCLM 1) _ ((ih (1::l)).const_smul I)
        have h3 := lift (actualDirectionCLM 2) _ ((ih (2::l)).const_smul I)
        have h4 := lift (actualDirectionCLM 3) _ ((ih (3::l)).const_smul I)
        exact ((((h0.add h1).sub h2).sub h3).sub h4)
      · intro z hz
        exact (actualResidualHasFDerivAt U sp hκ l z hz).hasFDerivWithinAt
  exact contDiffOn_infty.2 fun n=>hAll n l

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.Spectral.actualResidualOperatorSmooth
