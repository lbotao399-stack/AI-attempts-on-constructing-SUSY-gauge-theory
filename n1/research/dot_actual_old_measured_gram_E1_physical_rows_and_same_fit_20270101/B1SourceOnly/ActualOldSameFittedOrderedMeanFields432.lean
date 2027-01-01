import ActualOldSameFitConjugatedPhysicalColumnCoordinates432
import LatticeDag.Ordered.Mean

/-! Original finite one-map release: the actual Short(8) fitted
coordinates and actual ordered inverse transport are first emitted
in one fixed homogeneous bare section. Coefficients are uniformly
bounded at each fixed released weight. This gives the exact target
ren_dim and ren_bound, then constructs the SAME map R0 in Fields.
No existing arbitrary R0 equality or separate fit is assumed.
The zero-mass scalar is chosen as the exact original meanO of this
same fitted map. This does not identify that mean with a chronological
scalar extraction or prove Contact, near_mean, or uniform words. -/
noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn

variable (W:ActualOldFittedInducedColumnCoordinates432)
variable {lift:Label→ₗ[ℂ]Raw}(b:Lift lift)

theorem actualOldFittedProfileAbsent432 (d i N:ℕ)(V:Label)
    (γ:List (Fin 4))(h: d<2*γ.length):
    actualOldFittedColumns432 W lift d V i N γ=0:=by
  change actualOldFittedProfileRow432 W lift d i N V γ=0
  simp only [actualOldFittedProfileRow432,Finsupp.finset_sum_apply,Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hn:W.profile d k≠γ:=by intro e;exact (not_le_of_gt h) (e ▸ W.profileLe d k)
  simp [Finsupp.single_apply,hn]

theorem actualOldFittedCoeffUniform432 (s:Region)(d:ℕ)(V:Label)
    (hCoord:∃K:ℝ,0≤K∧∀i N,s d i N→∀k,‖actualOldFittedHalfCoordinate432 W d i N V k‖≤K)
    (γ:List (Fin 4))(l:List Factor):
    ∃C:ℝ,0≤C∧∀i N,s d i N→‖coeff l (actualOldFittedColumns432 W lift d V i N γ)‖≤C:=by
  obtain ⟨K,hK,hBound⟩:=hCoord
  let F:Fin (W.n d)→Raw:=fun k=>Finsupp.single (W.profile d k) (lift (W.label d k)) γ
  refine ⟨K*(∑k,‖coeff l (F k)‖),by positivity,?_⟩
  intro i N hi
  change ‖coeffL l (actualOldFittedProfileRow432 W lift d i N V γ)‖≤_
  simp only [actualOldFittedProfileRow432,Finsupp.finset_sum_apply,Finsupp.smul_apply,map_sum,map_smul]
  calc
    _≤∑k,‖actualOldFittedHalfCoordinate432 W d i N V k • coeffL l (F k)‖:=
      norm_sum_le _ _
    _=∑k,‖actualOldFittedHalfCoordinate432 W d i N V k‖*‖coeff l (F k)‖:=by
      simp [norm_smul,coeff]
    _≤∑k,K*‖coeff l (F k)‖:=
      Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hBound i N hi k) (norm_nonneg _))
    _=_:=by rw [Finset.mul_sum]

theorem actualOldFittedColumnsPriced432 (tr:Trajectory)(s:Region)
    (hCoord:∀d V,PureWeight d V→∃K:ℝ,0≤K∧
      ∀i N,s d i N→∀k,‖actualOldFittedHalfCoordinate432 W d i N V k‖≤K):
    Priced tr s (actualOldFittedColumns432 W lift):=by
  intro d V hv
  constructor
  · intro i N hi γ
    exact actualOldFittedColumnDim432 W b d i N V γ
  · intro γ l ε he
    by_cases hγ:2*γ.length≤d
    · by_cases hl:wordWeight l≤d-2*γ.length
      · obtain ⟨C,hC,hbound⟩:=actualOldFittedCoeffUniform432 W s d V (hCoord d V hv) γ l
        obtain ⟨B,hB⟩:=tr.a_lim.bddAbove_range
        let p:ℝ:=ε+((d:ℝ)-2*γ.length-wordWeight l)/2
        have hp:0≤p:=by
          have hdim:(wordWeight l)+2*γ.length≤d:=by omega
          have hr:(wordWeight l:ℝ)+2*γ.length≤d:=by exact_mod_cast hdim
          dsimp [p];linarith
        refine ⟨C*B^p,fun i N hi=> (hbound i N hi).trans ?_⟩
        have ha:=tr.a_pos N
        rw [show -ε-((d:ℝ)-2*γ.length-wordWeight l)/2 = -p by unfold p;ring,
          Real.rpow_neg ha.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos ha p)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ha.le (hB (Set.mem_range_self N)) hp) hC
      · refine ⟨0,fun i N hi=>?_⟩
        have hz:coeff l (actualOldFittedColumns432 W lift d V i N γ)=0:=by
          by_contra hn
          exact hl (letter_bound (actualOldFittedColumnDim432 W b d i N V γ).1 l hn)
        simp [hz]
    · refine ⟨0,fun i N hi=>?_⟩
      simp [actualOldFittedProfileAbsent432 W d i N V γ (Nat.lt_of_not_ge hγ)]

/-- Actual ordered delayed release on each original homogeneous
weight. The cutoff threshold includes the genuine q+2K_q start
and the period threshold; chosen before subsequence selection. -/
variable (P:Programme)
def actualOldFittedRegion432 (i₀:ℕ→ℕ)(N₀:ℕ→ℕ→ℕ):Region:=
  fun d i N=>i₀ d≤i∧N₀ d i≤N

theorem actualOldSameFittedOrderedMeanFields432
    (i₀:ℕ→ℕ)(N₀:ℕ→ℕ→ℕ)
    (hCoord:∀d V,PureWeight d V→∃K:ℝ,0≤K∧
      ∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀k,‖actualOldFittedHalfCoordinate432 W d i N V k‖≤K)
    (hA:∀d V,PureWeight d V→∀i N,actualOldFittedRegion432 i₀ N₀ d i N→
      W.A d i N (lQuarter V)=actualOldReadQuarter432 W d i N (W.A d i N V))
    (hL:∀d V,PureWeight d V→∀i N,actualOldFittedRegion432 i₀ N₀ d i N→∀x,
      W.transport d i N (actualOldCoordQuarter432 W d x)=
        actualOldCoordQuarter432 W d (W.transport d i N x))
    (hMirror:mirrorActive (actualOldFittedRegion432 i₀ N₀) (actualOldFittedColumns432 W lift))
    (R:Renormalization P.tr)
    (z:ℕ→ℕ→Label→Test→ℂ)
    (G:Set Label):
    ∃o:Ordered.Fields P,
      fam o.R0=combine (switched (actualOldFittedRegion432 i₀ N₀)
        (actualOldFittedColumns432 W lift) lift) ∧
      o.z0=meanO (atZero o.R0) ∧
      Covariant o.R0 ∧ Aligned o.R0 ∧ NullTwist.exteriorTest o.R0 G:=by
  let s:=actualOldFittedRegion432 i₀ N₀
  let J:=actualOldFittedColumns432 W lift
  have hpriced:Priced P.tr s J:=actualOldFittedColumnsPriced432 W b P.tr s hCoord
  have ht:turnActive s J:=by
    intro d V hv i N hi γ
    exact actualOldFittedRowQuarter432 W b d i N V
      (actualOldSameFitCoordQuarter432 W d i N V
        (hA d V hv i N hi) (hL d V hv i N hi)) γ
  obtain ⟨R0,e,_⟩:=build hpriced b
  let o:Ordered.Fields P:=⟨R,z,R0,meanO (atZero R0)⟩
  exact ⟨o,e,rfl,(glued_mirror b e).mpr hMirror,(glued_turn b e).mpr ht,
    turn_of_columns (delayed i₀ N₀) (realized e) ht⟩

end WeightTurn
