import SelectedSector.Roster
import XuGap.WardAdjoint

/-! Exact transfer of a three-word relation by its nonnegative norm.
Only the ordinary Gram reads of the three ordered inputs enter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

variable {x y z : H} {u v w : ∀ l, K l}

theorem Read.scale_left (h : Read μ x u y v) (c : ℂ) :
    Read μ (c • x) (fun l => c • u l) y v := by
  simp only [Read,inner_smul_left]
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem Read.scale_right (h : Read μ x u y v) (c : ℂ) :
    Read μ x u (c • y) (fun l => c • v l) := by
  simp only [Read,inner_smul_right]
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

theorem Read.three {t : H} {q : ∀ l, K l}
    (a : Read μ t q x u) (b : Read μ t q y v) (d : Read μ t q z w) (c : ℂ) :
    Read μ t q (c • (x-y) - z) (fun l => c • (u l - v l) - w l) :=
  ((a.sub_right b).scale_right c).sub_right d

theorem Read.null (a : Read μ x u x u) (h : x = 0) : ∀ᵐ l ∂μ, u l = 0 := by
  obtain ⟨hi,he⟩ := a.norm_sq
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have k := (integral_eq_zero_iff_of_nonneg (fun l => sq_nonneg _) hi).mp he
  filter_upwards [k] with l hl
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl)

variable {ι : Type} [CompleteSpace H] [∀ l, CompleteSpace (K l)]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ} {R : Roster C T G}

theorem Roster.carries.three (a : R.carries x u) (b : R.carries y v) (d : R.carries z w)
    (c : ℂ) (h : c • (x-y) - z = 0) : ∀ᵐ l ∂C.ν, c • (u l - v l) - w l = 0 := by
  have r {t : H} {q : ∀ l, K l} (e : R.carries t q) :=
    (e.read a).three (e.read b) (e.read d) c
  exact ((((r a).sub_left (r b)).scale_left c).sub_left (r d)).null h

omit [CompleteSpace H] in
theorem dense_detect (b : ℕ → H) (hd : Dense (↑(Submodule.span ℂ (range b)) : Set H))
    (v : H) (h : ∀ i, ⟪b i,v⟫_ℂ = 0) : v = 0 := by
  apply hd.eq_zero_of_inner_left (𝕜 := ℂ)
  rintro ⟨x,hx⟩
  change ⟪v,x⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [←inner_conj_symm,h,map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right,ha,hb,zero_add]
  | smul z a _ ha => rw [inner_smul_right,ha,mul_zero]

omit [CompleteSpace H] in
theorem dense_adjoint {D : Submodule ℂ H} {A B : Module.End ℂ D}
    (h : CoreAdjoint A B) (b : ℕ → D)
    (hd : Dense (↑(Submodule.span ℂ (range (fun i => (b i:H)))) : Set H))
    (e : ∀ i, A (b i) = 0) : A = 0 := by
  have hb (u : D) : B u = 0 := by
    apply Subtype.ext
    apply dense_detect _ hd
    intro i
    change ⟪b i,B u⟫_ℂ = 0
    rw [←h,e,inner_zero_left]
  apply LinearMap.ext
  intro u
  rw [LinearMap.zero_apply]
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [h,hb,inner_zero_right]

#print axioms XuGap.SelectedSector.Read.scale_left
#print axioms XuGap.SelectedSector.Read.scale_right
#print axioms XuGap.SelectedSector.Read.three
#print axioms XuGap.SelectedSector.Read.null
#print axioms XuGap.SelectedSector.Roster.carries.three
#print axioms XuGap.SelectedSector.dense_detect
#print axioms XuGap.SelectedSector.dense_adjoint
end XuGap.SelectedSector
