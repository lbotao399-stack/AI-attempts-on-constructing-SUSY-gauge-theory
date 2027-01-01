import WeightTurn.Supply
import WeightTurn.Bound
import ActualOldFitInvariantReadingKernel432

/-! Finite complete profile coefficient coordinates of the actual
Short(8)/Columns(6),(7) fit, at each fixed released observation
level. Numerical base matrices, exact profile roster, source
linearity and finite bounds are explicit original-source inputs.
No independently averaged output column. -/
noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open LatticeDag.Ordered LatticeDag.OneMap OrderedIndex
namespace WeightTurn

structure ActualOldFittedInducedColumnCoordinates432 where
  n : ℕ → ℕ
  readings : ℕ → ℕ
  label : ∀ d, Fin (n d) → Label
  profile : ∀ d, Fin (n d) → List (Fin 4)
  profileLe : ∀ d k, 2*(profile d k).length≤d
  labelDim : ∀ d k, label d k ∈ Label.dim (d-2*(profile d k).length)
  phase : ∀ d, Fin (n d) → ℂ
  phaseLabel : ∀ d k, lQuarter (label d k) = phase d k • label d k
  -- The complete finite P D_q reading map, not merely a leading block.
  B : ∀ d i N, (Fin (n d) → ℂ) ≃ₗ[ℂ] (Fin (readings d) → ℂ)
  -- The literal P A_q and profile attachment from Short(7),(8).
  A : ∀ d i N, Label →ₗ[ℂ] (Fin (readings d) → ℂ)
  -- The actual ordered inverse transport L_{q,r}^{-1} on the same profile list.
  transport : ∀ d i N, (Fin (n d) → ℂ) →ₗ[ℂ] (Fin (n d) → ℂ)
  referenceInvFourth : ∀ d, ℂ

def actualOldFittedHalfCoordinate432 (W:ActualOldFittedInducedColumnCoordinates432)
    (d i N:ℕ)(V:Label) : Fin (W.n d) → ℂ:=
  W.referenceInvFourth d • W.transport d i N
    ((W.B d i N).symm (W.A d i N V))

def actualOldFittedProfileRow432 (W:ActualOldFittedInducedColumnCoordinates432)
    (lift : Label →ₗ[ℂ] Raw)(d i N:ℕ)(V:Label):
    List (Fin 4) →₀ Raw:=
  ∑ k:Fin (W.n d), actualOldFittedHalfCoordinate432 W d i N V k •
    Finsupp.single (W.profile d k) (lift (W.label d k))

def actualOldFittedColumns432 (W:ActualOldFittedInducedColumnCoordinates432)
    (lift:Label→ₗ[ℂ] Raw) : Columns:=fun d=>
  {toFun:=fun V i N=>actualOldFittedProfileRow432 W lift d i N V
   map_add':=by
     intro V U
     funext i N
     simp [actualOldFittedProfileRow432,actualOldFittedHalfCoordinate432,map_add,smul_add,add_smul,Finset.sum_add_distrib]
   map_smul':=by
     intro c V
     funext i N
     simp [actualOldFittedProfileRow432,actualOldFittedHalfCoordinate432,map_smul,Finset.smul_sum,smul_smul,mul_comm,mul_left_comm]}

variable (W:ActualOldFittedInducedColumnCoordinates432)
def actualOldCoordQuarter432 (d:ℕ)(x:Fin (W.n d)→ℂ):Fin (W.n d)→ℂ:=
  fun k=>W.phase d k*x k
def actualOldReadQuarter432 (d i N:ℕ)(x:Fin (W.readings d)→ℂ):Fin (W.readings d)→ℂ:=
  W.B d i N (actualOldCoordQuarter432 W d ((W.B d i N).symm x))

theorem actualOldFittedInducedReadAction432 (d i N:ℕ)(x:Fin (W.n d)→ℂ):
    W.B d i N (actualOldCoordQuarter432 W d x)=
      actualOldReadQuarter432 W d i N (W.B d i N x):=by
  simp [actualOldReadQuarter432]

theorem actualOldSameFitCoordQuarter432 (d i N:ℕ)(V:Label)
    (hA:W.A d i N (lQuarter V)=actualOldReadQuarter432 W d i N (W.A d i N V))
    (hL:∀x,W.transport d i N (actualOldCoordQuarter432 W d x)=
      actualOldCoordQuarter432 W d (W.transport d i N x)):
    actualOldFittedHalfCoordinate432 W d i N (lQuarter V)=
      actualOldCoordQuarter432 W d (actualOldFittedHalfCoordinate432 W d i N V):=by
  have he:(W.B d i N).symm (W.A d i N (lQuarter V))=
      actualOldCoordQuarter432 W d ((W.B d i N).symm (W.A d i N V)):=by
    apply (W.B d i N).injective
    rw [LinearEquiv.apply_symm_apply,actualOldFittedInducedReadAction432,LinearEquiv.apply_symm_apply,hA]
  simp only [actualOldFittedHalfCoordinate432,he,hL]
  funext k
  simp [actualOldCoordQuarter432,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm]

theorem actualOldFittedRowQuarter432 {lift:Label→ₗ[ℂ] Raw}(b:Lift lift)
    (d i N:ℕ)(V:Label)
    (hc:actualOldFittedHalfCoordinate432 W d i N (lQuarter V)=
      actualOldCoordQuarter432 W d (actualOldFittedHalfCoordinate432 W d i N V))
    (γ:List (Fin 4)):
    rawQuarter (actualOldFittedColumns432 W lift d V i N γ)=
      actualOldFittedColumns432 W lift d (lQuarter V) i N γ:=by
  change rawQuarter (actualOldFittedProfileRow432 W lift d i N V γ)=
    actualOldFittedProfileRow432 W lift d i N (lQuarter V) γ
  simp only [actualOldFittedProfileRow432,Finsupp.finset_sum_apply,Finsupp.smul_apply,map_sum,map_smul,hc]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h:γ=W.profile d k
  · rw [Finsupp.single_apply,if_pos h,Finsupp.single_apply,if_pos h,←b.phase,W.phaseLabel,map_smul]
    simp [actualOldCoordQuarter432,smul_smul,mul_comm]
  · simp [Finsupp.single_apply,h]

/-- No refitting on the target profile index: each actual coordinate
retains its complete original label and ordered derivative profile. -/
theorem actualOldFittedColumnDim432 {lift:Label→ₗ[ℂ] Raw}(b:Lift lift)
    (d i N:ℕ)(V:Label)(γ:List (Fin 4)):
    actualOldFittedColumns432 W lift d V i N γ∈polyDim (d-2*γ.length):=by
  change actualOldFittedProfileRow432 W lift d i N V γ∈_
  simp only [actualOldFittedProfileRow432,Finsupp.finset_sum_apply,Finsupp.smul_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  by_cases h:W.profile d k=γ
  · simpa [Finsupp.single_apply,h] using b.filtered _ _ (W.labelDim d k)
  · simp [Finsupp.single_apply,h]

end WeightTurn
