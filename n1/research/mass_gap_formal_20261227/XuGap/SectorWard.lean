import XuGap.WardWords

/-!
# The local translation identity on a cyclic family

The operators and their formal adjoints act on the smooth domain.
Only vectors with energy at most d enter the two charge limits.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {D : TripleIndex → HookFn →ₗ[ℝ] Module.End ℂ S.resolution.smooth}

theorem ContinuumSector.ground_energy :
    X.fields.susy.P 0 X.fields.vacuum = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm ((X.energy.low 0 le_rfl _ X.ground).trans (by simp)) (norm_nonneg _)

theorem ContinuumSector.energy_word (h : X.fields.compactLaw D)
    (l : List (X.fields.fields univ)) :
    ∀ᶠ R in atTop, X.fields.susy.P 0 (X.fields.word l) =
      coordinateCharge D 0 R (X.fields.word l) -
        X.fields.operatorWord l (coordinateCharge D 0 R X.fields.vacuum) := by
  filter_upwards [X.fields.translate_word h l] with R hr
  have e := DFunLike.congr_fun (hr 0).eq X.fields.vacuum
  simp only [Module.End.mul_apply,LinearMap.sub_apply,X.fields.raisedP_zero,X.fields.word_apply,X.ground_energy,
    sub_zero] at e
  rw [eq_sub_iff_add_eq,add_comm]
  exact (sub_eq_iff_eq_add.mp e).symm

def SymmetricOnCore {V : Submodule ℂ H} (L : Module.End ℂ V) : Prop :=
  ∀ v w : V, ⟪(v : H),(L w : H)⟫_ℂ = ⟪(L v : H),(w : H)⟫_ℂ

def ChargeDies (S : JointSpectrum H)
    (D : TripleIndex → HookFn →ₗ[ℝ] Module.End ℂ S.resolution.smooth) (e : ℝ) : Prop :=
  ∀ v : S.resolution.smooth, S.cut e v = v →
    Tendsto (fun R => (coordinateCharge D 0 R v : H)) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem vanish_by_matrix_limits {a b : ℝ → H}
    (h₁ : Tendsto a atTop (𝓝 0)) (h₂ : Tendsto b atTop (𝓝 0))
    (u v : H) (c : ℂ) (h : ∀ᶠ R in atTop, c = ⟪a R,u⟫_ℂ - ⟪v,b R⟫_ℂ) :
    c = 0 := by
  have ht : Tendsto (fun R => ⟪a R,u⟫_ℂ -
      ⟪v,b R⟫_ℂ) atTop
      (𝓝 (⟪(0 : H),u⟫_ℂ - ⟪v,(0 : H)⟫_ℂ)) :=
    (h₁.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).sub
      ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) h₂)
  simp only [inner_zero_left,inner_zero_right,sub_zero] at ht
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr' (Filter.EventuallyEq.symm h))

theorem ContinuumSector.ward_vanish {d : ℝ} (hd : 0 < d) (h : X.fields.compactLaw D)
    (hs : ∀ R, 0 < R → SymmetricOnCore (coordinateCharge D 0 R))
    (hz : ChargeDies S D d) : S.HP d = 0 := by
  refine ContinuousLinearMap.ext_on (X.fields.word_dense X.cyclic) ?_
  rintro _ ⟨l,rfl⟩
  change S.HP d (X.fields.word l) = 0
  apply ext_inner_left ℂ
  intro v
  let w : S.resolution.smooth := ⟨S.cut d v,S.cut_smooth d v⟩
  let A := X.fields.adjointWord l w
  have hw : S.cut d w = (w : H) := X.energy.idem d hd.le v
  have h₁ := hz w hw
  have h₂ := hz X.fields.vacuum (S.cut_ground X.ground hd.le)
  rw [inner_zero_right]
  refine vanish_by_matrix_limits h₁ h₂ (X.fields.word l : H) (A : H) _ ?_
  filter_upwards [X.energy_word h l,eventually_gt_atTop 0] with R hr hR
  rw [← (X.generators 0).energy d hd.le,← X.energy.hermitian d hd.le,hr]
  have hbr (z : S.resolution.smooth) :
      ⟪(w : H),(X.fields.operatorWord l z : H)⟫_ℂ = ⟪(A : H),(z : H)⟫_ℂ := by
    rw [← inner_conj_symm,X.fields.word_adjoint,inner_conj_symm]
  simp only [Submodule.coe_sub,inner_sub_right]
  rw [← hs R hR w (X.fields.word l),← hbr]

#print axioms XuGap.ContinuumSector.ground_energy
#print axioms XuGap.ContinuumSector.energy_word
#print axioms XuGap.vanish_by_matrix_limits
#print axioms XuGap.ContinuumSector.ward_vanish

end XuGap
