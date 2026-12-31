import ChargeLimit.PatchAction
import ChargeLimit.Insertions
import ChargeLimit.Invariance
import ChargeLimit.Separating

/-! On a single compact insertion, a weak limit annihilating
the vacuum gives an exact vector formula even if the original
operator domain is larger than the word domain. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
open Cells
variable {T : QuantumTheory} {J : Current T} {Q : T.domain →ₗ[ℂ] T.H}
    {A B : Op T} {σ : ℂ} {i : ℕ}

theorem weak_action (V : SectorBase T) (h : Represents J.J Q)
    (hz : Q (vacuum (kinBase V)) = 0) (ha : Adj A B) (hs : StableAt J A σ i) :
    Q (A (vacuum (kinBase V))) = (δ (J.J standard i) A σ (vacuum (kinBase V)):T.H) := by
  let Ω := vacuum (kinBase V)
  apply (domain_dense V).eq_of_inner_right ℂ
  intro u hu
  let b : T.domain := ⟨u,hu⟩
  have ht := (h (A Ω) standard b).sub ((h Ω standard (B b)).const_mul σ)
  rw [show Q Ω = 0 from hz,inner_zero_right,mul_zero,sub_zero] at ht
  refine tendsto_nhds_unique (ht.congr' ?_) (tendsto_const_nhds (f:=atTop (α:=ℕ)))
  filter_upwards [hs] with n hn
  rw [hn]
  change ⟪(b:T.H),(J.J standard n (A Ω):T.H)⟫_ℂ -
    σ * ⟪(B b:T.H),(J.J standard n Ω:T.H)⟫_ℂ =
      ⟪(b:T.H),(δ (J.J standard n) A σ Ω:T.H)⟫_ℂ
  simp only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,ha _ _]

theorem weak_tile (V : SectorBase T) (h : Represents J.J Q)
    (hz : Q (vacuum (kinBase V)) = 0) {F : Test → Op T} (hf : OddForm T F) :
    Q (F (tile standard) (vacuum (kinBase V))) =
      ((J.J standard 11 * F (tile standard) + F (tile standard) * J.J standard 11)
        (vacuum (kinBase V)):T.H) := by
  have ht : tile standard ∈ supported 4 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    simpa using standard_support x hx
  obtain ⟨_,ha⟩ := hf.adjoint (kinBase V) (tile standard)
  rw [weak_action V h hz ha (odd_at (kinBase V) J hf ht)]
  simp [δ,innerIndex]

theorem weak_silent (V : SectorBase T) (h : Represents J.J Q)
    (hz : Q (vacuum (kinBase V)) = 0) (ht : J.S 3 (tile standard) = 0)
    (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    Q (T.field l f (vacuum (kinBase V))) = 0 := by
  obtain ⟨i,hi,he⟩ := ((fixed_field (kinBase V) J l f hf).and
    (tile_silent (kinBase V) J ht l hf)).exists
  rw [weak_action V h hz (field_adj (kinBase V) l f) hi,he,LinearMap.zero_apply,
    Submodule.coe_zero]

theorem vacuum_of_charges_zero (W : IsWightman T) (a : Supersymmetry T) (v : T.domain)
    (hq : ∀ α, a.Q α v = 0) (hs : ∀ α, a.Qstar α v = 0) :
    ∃ z : ℂ, (v:T.H) = z • T.vacuum := by
  apply vacuum_of_mixed_zero W
  intro α β u
  rw [momentumForm_mixed (base W),← a.algebra,hq,hs,inner_zero_right,inner_zero_right,add_zero]

end ChargeLimit.Physical
