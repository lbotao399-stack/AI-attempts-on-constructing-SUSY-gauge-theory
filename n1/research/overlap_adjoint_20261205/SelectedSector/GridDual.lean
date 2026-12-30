import SelectedSector.SpectralCharge
import SelectedSector.GridDense

/-! A dense word family and the same countably many translated
words determine every adjoint graph. No graph density hypothesis
on these compact words is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {G : Module.End ℂ S.resolution.smooth}
    {r : EnergyCut G S.cut} {A : CoreField S.resolution.smooth}
    {w : ℕ → S.resolution.smooth} {x y : H}

theorem grid_read {u v a b : H}
    (h : ∀ n j k, ⟪S.U (difference n j k) u,a⟫_ℂ = ⟪S.U (difference n j k) v,b⟫_ℂ)
    (e : ℝ) : ⟪S.cut e u,a⟫_ℂ = ⟪S.cut e v,b⟫_ℂ := by
  have he (p : FourMomentum) : ⟪a,S.U p u⟫_ℂ = ⟪b,S.U p v⟫_ℂ := by
    have hl := ((S.U_strong u).tendsto p).comp (grid_dense p)
    have hr := ((S.U_strong v).tendsto p).comp (grid_dense p)
    apply tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜:=ℂ) hl)
    apply (tendsto_const_nhds.inner (𝕜:=ℂ) hr).congr'
    apply Eventually.of_forall
    intro n
    change ⟪b,S.U (displace p n) v⟫_ℂ = ⟪a,S.U (displace p n) u⟫_ℂ
    rw [←inner_conj_symm (𝕜:=ℂ) b _,←inner_conj_symm (𝕜:=ℂ) a _]
    exact congrArg (starRingEnd ℂ) (h n _ _).symm
  rw [←inner_conj_symm (𝕜:=ℂ) (S.cut e u) a,←inner_conj_symm (𝕜:=ℂ) (S.cut e v) b]
  exact congrArg (starRingEnd ℂ) (actualSectorsSameRead S a u b v he (energySymbol_bounded e))

def GridDual (S : JointSpectrum H) (A : CoreField S.resolution.smooth)
    (w : ℕ → S.resolution.smooth) (x y : H) : Prop :=
  ∀ i n j k, ⟪S.U (difference n j k) (A.act (w i)),x⟫_ℂ =
    ⟪S.U (difference n j k) (w i),y⟫_ℂ

theorem GridDual.reverse (h : GridDual S A w x y)
    (hd : Dense (↑(Submodule.span ℂ (range fun i => (w i:H))) : Set H))
    (hb : CutPreserving r A.reverse) :
    (A.reverse.closure S.resolution.dense).Rel x y := by
  apply (hb.maximal _ _).mpr
  intro e he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hd.eq_zero_of_inner_left (𝕜:=ℂ)
  rintro ⟨z,hz⟩
  change ⟪_,z⟫_ℂ = 0
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    apply inner_eq_zero_symm.mp
    rw [inner_sub_right,sub_eq_zero]
    change ⟪(w i:H),(A.back (r.core he x):H)⟫_ℂ = ⟪(w i:H),S.cut e y⟫_ℂ
    rw [← A.formal]
    change ⟪(A.act (w i):H),S.cut e x⟫_ℂ = _
    rw [← (S.cut_band e).hermitian,← (S.cut_band e).hermitian]
    exact grid_read (h i) e
  | zero => rw [inner_zero_right]
  | add _ _ _ _ h₁ h₂ => rw [inner_add_right,h₁,h₂,add_zero]
  | smul _ _ _ h₁ => rw [inner_smul_right,h₁,mul_zero]

#print axioms XuGap.SelectedSector.grid_read
#print axioms XuGap.SelectedSector.GridDual
#print axioms XuGap.SelectedSector.GridDual.reverse
end XuGap.SelectedSector
