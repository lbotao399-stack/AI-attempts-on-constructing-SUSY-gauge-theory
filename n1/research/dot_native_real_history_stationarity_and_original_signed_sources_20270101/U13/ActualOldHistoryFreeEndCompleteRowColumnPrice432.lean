import ActualOldHistoryFreeEndEndpointSpinCard432

/-! Full actual free-end positive row and column budgets,
one original Fourier scalar sum at fixed current history.
The true endpoint count is 4 or 4 L^4 at each exact lift.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (hNM:N.val=s.L*M.val)
variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(F:LiftVector→ℝ)
variable (hF:∀d,0≤F d)
variable (hEp:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d i j‖≤F d)
variable (hEh:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d i j‖≤F d)
local notation "Ep"=>actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a
local notation "Eh"=>actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a
local notation "P"=>actualOldFreeEndWeightedScalarPrice432 s a F
variable (B:ℝ)(hS:Summable P)(hB:(∑'d,P d)≤B)

theorem actualOldHistoryFreeParticleRowPrice432(i:SpinSite M)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)∧
      (∑'d:LiftVector,∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤(4*(s.L:ℝ)^4)*B:=by
  classical
  have hP:∀d,0≤P d:=fun d=>mul_nonneg (hF d) (Real.exp_pos _).le
  have h0:∀d:LiftVector,0≤∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d:=
    fun d=>Finset.sum_nonneg(fun j _=>mul_nonneg (norm_nonneg _) ((Ep).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑j:SpinSite N,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤(4*(s.L:ℝ)^4)*P d:=by
    intro d
    calc
      _≤∑j:SpinSite N,if actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d then P d else 0:=
        Finset.sum_le_sum(fun j _=>actualOldHistoryFreeEpWeightedPathPrice432 hs s U cut r a ha F hF hEp i j d c e)
      _=(((Finset.univ:Finset (SpinSite N)).filter (fun j=>actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldParticleFineEndpointSpinCard432 s.L s.positive i d) (hP d)
  have hh:=hS.mul_left (4*(s.L:ℝ)^4)
  have ht:=Summable.of_nonneg_of_le h0 hb hh
  refine ⟨ht,(ht.tsum_le_tsum hb hh).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem actualOldHistoryFreeParticleColumnPrice432(j:SpinSite N)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)∧
      (∑'d:LiftVector,∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤(4)*B:=by
  classical
  have hP:∀d,0≤P d:=fun d=>mul_nonneg (hF d) (Real.exp_pos _).le
  have h0:∀d:LiftVector,0≤∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d:=
    fun d=>Finset.sum_nonneg(fun i _=>mul_nonneg (norm_nonneg _) ((Ep).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑i:SpinSite M,‖(Ep).coeff i j d c e‖*(Ep).weight i j d)≤(4)*P d:=by
    intro d
    calc
      _≤∑i:SpinSite M,if actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d then P d else 0:=
        Finset.sum_le_sum(fun i _=>actualOldHistoryFreeEpWeightedPathPrice432 hs s U cut r a ha F hF hEp i j d c e)
      _=(((Finset.univ:Finset (SpinSite M)).filter (fun i=>actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldParticleCoarseEndpointSpinCard432 s.L s.positive hNM j d) (hP d)
  have hh:=hS.mul_left (4)
  have ht:=Summable.of_nonneg_of_le h0 hb hh
  refine ⟨ht,(ht.tsum_le_tsum hb hh).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem actualOldHistoryFreeHoleRowPrice432(i:SpinSite N)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)∧
      (∑'d:LiftVector,∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤(4)*B:=by
  classical
  have hP:∀d,0≤P d:=fun d=>mul_nonneg (hF d) (Real.exp_pos _).le
  have h0:∀d:LiftVector,0≤∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d:=
    fun d=>Finset.sum_nonneg(fun j _=>mul_nonneg (norm_nonneg _) ((Eh).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑j:SpinSite M,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤(4)*P d:=by
    intro d
    calc
      _≤∑j:SpinSite M,if actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d then P d else 0:=
        Finset.sum_le_sum(fun j _=>actualOldHistoryFreeEhWeightedPathPrice432 hs s U cut r a ha F hF hEh i j d c e)
      _=(((Finset.univ:Finset (SpinSite M)).filter (fun j=>actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldHoleCoarseEndpointSpinCard432 s.L s.positive hNM i d) (hP d)
  have hh:=hS.mul_left (4)
  have ht:=Summable.of_nonneg_of_le h0 hb hh
  refine ⟨ht,(ht.tsum_le_tsum hb hh).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

theorem actualOldHistoryFreeHoleColumnPrice432(j:SpinSite M)(c e:Fin 3):
    Summable(fun d:LiftVector=>∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)∧
      (∑'d:LiftVector,∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤(4*(s.L:ℝ)^4)*B:=by
  classical
  have hP:∀d,0≤P d:=fun d=>mul_nonneg (hF d) (Real.exp_pos _).le
  have h0:∀d:LiftVector,0≤∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d:=
    fun d=>Finset.sum_nonneg(fun i _=>mul_nonneg (norm_nonneg _) ((Eh).weight_nonneg i j d))
  have hb:∀d:LiftVector,(∑i:SpinSite N,‖(Eh).coeff i j d c e‖*(Eh).weight i j d)≤(4*(s.L:ℝ)^4)*P d:=by
    intro d
    calc
      _≤∑i:SpinSite N,if actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d then P d else 0:=
        Finset.sum_le_sum(fun i _=>actualOldHistoryFreeEhWeightedPathPrice432 hs s U cut r a ha F hF hEh i j d c e)
      _=(((Finset.univ:Finset (SpinSite N)).filter (fun i=>actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d)).card:ℝ)*P d:=by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldHoleFineEndpointSpinCard432 s.L s.positive j d) (hP d)
  have hh:=hS.mul_left (4*(s.L:ℝ)^4)
  have ht:=Summable.of_nonneg_of_le h0 hb hh
  refine ⟨ht,(ht.tsum_le_tsum hb hh).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end
end Step17Source.Occupied.Marked
