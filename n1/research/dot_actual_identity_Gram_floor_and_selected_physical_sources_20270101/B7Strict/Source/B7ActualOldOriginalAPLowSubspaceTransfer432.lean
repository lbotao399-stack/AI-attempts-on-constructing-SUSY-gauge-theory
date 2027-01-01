import B7ActualOldOriginalAPLowRankMassive432

/-! Exact same-raw finite approximate low-mode subspace transfer for the
literal original massive overlap matrices. The seam rank price is paid
by intersecting the original physical subspace with the actual kernel of
the low-rank piece; no diagonal normalization or inferred distribution. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def rawL2Norm (v:Slot n→ℂ):ℝ:=‖((WithLp.linearEquiv 2 ℂ (Slot n→ℂ)).symm v)‖

theorem rawL2Norm_sub (v w:Slot n→ℂ):rawL2Norm (v-w)≤rawL2Norm v+rawL2Norm w:=by
  unfold rawL2Norm
  rw [map_sub]
  exact norm_sub_le _ _

theorem rawL2Norm_op (A:Op n)(v:Slot n→ℂ):rawL2Norm (A*ᵥ v)≤‖A‖*rawL2Norm v:=by
  exact Matrix.l2_opNorm_mulVec A ((WithLp.equiv 2 (Slot n→ℂ)).symm v)

theorem rawL2Norm_nonneg (v:Slot n→ℂ):0≤rawL2Norm v:=norm_nonneg _

theorem lowSubspace_intersect_kernel (L:Op n)(V:Submodule ℂ (Slot n→ℂ)):
    Module.finrank ℂ V≤Module.finrank ℂ (V⊓LinearMap.ker L.mulVecLin:Submodule ℂ (Slot n→ℂ))+L.rank:=by
  let K:=LinearMap.ker L.mulVecLin
  have hp:=Submodule.finrank_sup_add_finrank_inf_eq V K
  have hk:=LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  have hs:=Submodule.finrank_le (V⊔K)
  change Module.finrank ℂ V≤Module.finrank ℂ (V⊓K:Submodule ℂ (Slot n→ℂ))+L.rank
  change L.rank+Module.finrank ℂ K=Module.finrank ℂ (Slot n→ℂ) at hk
  omega

theorem physical_lowSubspace_rank_transfer (A B L E:Op n)(r:ℕ)(ε t:ℝ)
    (h:A-B=L+E)(hr:L.rank≤r)(he:‖E‖≤ε)
    (V:Submodule ℂ (Slot n→ℂ))
    (hV:∀ v∈V,rawL2Norm (A*ᵥ v)≤t*rawL2Norm v):
    ∃ W:Submodule ℂ (Slot n→ℂ),W≤V ∧ Module.finrank ℂ V≤Module.finrank ℂ W+r ∧
      ∀v∈W,rawL2Norm (B*ᵥ v)≤(t+ε)*rawL2Norm v:=by
  refine ⟨V⊓LinearMap.ker L.mulVecLin,inf_le_left,
    (lowSubspace_intersect_kernel L V).trans (Nat.add_le_add_left hr _),?_⟩
  intro v hv
  have hvV:=Submodule.mem_inf.mp hv |>.1
  have hvK:=Submodule.mem_inf.mp hv |>.2
  have hl:L*ᵥ v=0:=LinearMap.mem_ker.mp hvK
  have hb:B*ᵥ v=A*ᵥ v-E*ᵥ v:=by
    have hh:=congrArg (fun M:Op n=>M*ᵥ v) h
    rw [Matrix.sub_mulVec,Matrix.add_mulVec,hl,zero_add] at hh
    calc
      B*ᵥ v = A*ᵥ v - (A*ᵥ v-B*ᵥ v):=by abel
      _=_:=by rw [hh]
  rw [hb]
  calc
    _≤rawL2Norm (A*ᵥ v)+rawL2Norm (E*ᵥ v):=rawL2Norm_sub _ _
    _≤t*rawL2Norm v+ε*rawL2Norm v:=add_le_add (hV v hvV)
      ((rawL2Norm_op E v).trans (mul_le_mul_of_nonneg_right he (rawL2Norm_nonneg v)))
    _=_:=by ring

theorem actual_AP_massive_lowSubspace (U:Config n)(β m t:ℝ)(R:ℕ)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)
    (V:Submodule ℂ (Slot n→ℂ))
    (hV:∀v∈V,rawL2Norm (massive U m*ᵥ v)≤t*rawL2Norm v):
    ∃ W:Submodule ℂ (Slot n→ℂ),W≤V ∧ Module.finrank ℂ V≤Module.finrank ℂ W+192*R*n^3 ∧
      ∀v∈W,rawL2Norm (Magnetic.massive U m*ᵥ v)≤(t+512 * |1-m| * qBound^R)*rawL2Norm v:=by
  obtain ⟨L,E,he,hr,hn⟩:=actual_AP_massive_lowRank_plus_small U β m R hA hP
  exact physical_lowSubspace_rank_transfer _ _ L E _ _ _ he hr hn V hV

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_massive_lowSubspace
