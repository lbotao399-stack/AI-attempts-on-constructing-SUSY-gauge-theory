import ActualOldNativeMfUniformCellDifferentiable432
import ActualOldNativeMfCellSeamFromAliases432
import ActualOldNativeMerTAliasSeam432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open Set
def actualOldNativeMnUniformWidth432(J K:ℕ)(κmin σ' γ:ℝ)(B:ActualRootBounds):ℝ:=
  min (actualOldHistUniformHWidth432 K κmin)
    (min (1/100) (actualOldHistUniformContourWidth432 K κmin
      (actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B)))
def actualOldNativeMnUniformConst432(K:ℕ)(κmin σ' γ:ℝ)(B:ActualRootBounds):ℝ:=
  let row:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  6*actualOldHistUniformDEntry432*max (Real.sqrt row.cdfine) (actualOldHistUniformEllCap432 K κmin row)*
    (Real.sqrt κmin)⁻¹
theorem actualOldNativeMnUniformEntry432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B))
    (a:Fin 4)(b:HistDoubledTwo):
    ‖actualOrdinaryMn (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B) p a b‖≤
      actualOldNativeMnUniformConst432 step.J κmin σ' γ B:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let Q:=Real.exp (1/100)+1
  let DD:=actualOldHistUniformDEntry432
  let JJ:=max (Real.sqrt next.cdfine) (actualOldHistUniformEllCap432 K κmin next)
  let w:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ B hmin hσ'
  have hw0:w≤1/100:=(min_le_right _ _).trans (min_le_left _ _)
  have hwO:w≤actualOldHistUniformContourWidth432 K κmin next:=(min_le_right _ _).trans (min_le_right _ _)
  have hn:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hJ:∀i j,‖actualJSymbol O row.σout row.cdout row.outRoot (-p) i j‖≤JJ:=by
    intro i j
    change ‖actualJSymbol O next.σfine next.cdfine next.fineRoot (-p) i j‖≤JJ
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryBound432 _ _ _ _ _ JJ
      ((Real.sqrt_nonneg _).trans (le_max_left _ _)) (le_max_left _ _)
    intro u v
    exact (actualOldDiagonalHistoryUniformEllEntryBound432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext _
      (actualOldNativeThinBoxMono432 w _ hwO (-p) hn) u v).trans (le_max_right _ _)
  have hD:∀i j,‖histD1star p i j‖≤DD:=by
    intro i j
    unfold histD1star histD1
    rw [Matrix.transpose_apply]
    have hcard:j.val.card≤4:=by simpa using Finset.card_le_univ j.val
    calc
      _≤∑u∈j.val,‖if j.val.erase u={i} then (-1:ℂ)^((j.val.filter (fun v=>v<u)).card)*histQ (-p) u else 0‖:=norm_sum_le _ _
      _≤∑u∈j.val,Q:=by
        apply Finset.sum_le_sum
        intro u _
        split
        · simpa [norm_mul,norm_pow,Q] using actualHistQUpper432 (-p) u (1/100) ((hn u).2.le.trans hw0)
        · simp [Q];positivity
      _≤_:=by
        rw [Finset.sum_const,nsmul_eq_mul]
        change (j.val.card:ℝ)*Q≤4*Q
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by dsimp [Q];positivity)
  have hJJ:0≤JJ:=(Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hDD:0≤DD:=by unfold DD actualOldHistUniformDEntry432;positivity
  have hP:=actualOldNativeMfMatMulEntryBound432 (histD1star p)
    (actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p)
    DD JJ hDD hJJ hD (fun i j=>hJ j i) a b
  have hcard:Fintype.card HistTwo=6:=by decide
  rw [hcard] at hP
  have hκp:0<step.κ:=hmin.trans_le hκs
  have hi:(Real.sqrt step.κ)⁻¹≤(Real.sqrt κmin)⁻¹:=
    (inv_le_inv₀ (Real.sqrt_pos.2 hκp) (Real.sqrt_pos.2 hmin)).mpr (Real.sqrt_le_sqrt hκs)
  change ‖((((Real.sqrt step.κ)⁻¹:ℝ):ℂ) • (histD1star p*
    actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p)) a b‖≤_
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h:=mul_le_mul hi hP (norm_nonneg _) (by positivity : 0≤(Real.sqrt κmin)⁻¹)
  exact h.trans_eq (by simp [actualOldNativeMnUniformConst432,DD,JJ,K,next];ring)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMnUniformEntry432
