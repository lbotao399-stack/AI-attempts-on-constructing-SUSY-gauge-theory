import D4Bridge.PairSqueeze

/-! Irreducibility of a tensor copy in any ambient action, by separating a proposed invariant subspace and sampling a scalar limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
def spinStable (A : Λ →* Module.End ℂ V) (U : Submodule ℂ V) : Prop :=
  ∀ g : Λ, ∀ v ∈ U, A g v ∈ U

theorem pair_stable {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E) :
    spinStable A (LinearMap.range E) := by
  rintro g _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span ℂ (range fun v : WeylPair × WeylPair =>
      spinPairPower m n v.1 v.2) := by rw [spinPair_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,d⟩,rfl⟩ := hx
    exact ⟨_, (h g u d).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx

theorem pair_first_span {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E)
    {U : Submodule ℂ V} (hu : spinStable A U) (he : E (pairFirst m n) ∈ U) :
    LinearMap.range E ≤ U := by
  rw [LinearMap.range_le_iff_comap]
  apply top_unique
  rw [← extremal_span (m+1) (n+1) isOpen_univ univ_nonempty, Submodule.span_le]
  rintro _ ⟨z,_,rfl⟩
  have hd : B.matrix (lowerLift B z) (spinUnit 0) = spinLine z := by
    rw [lower_left]
    ext k
    fin_cases k <;> simp [spinLine,spinUnit,Pi.single_apply]
  have h' := hu (lowerLift B z) _ he
  have he' : dottedMap (B.matrix (lowerLift B z)) (spinUnit 0) = conj (spinLine z) := by
    change conj (B.matrix _ (conj (spinUnit 0))) = _
    rw [spinUnit_real,hd]
  rw [pairFirst,h _ _ _,hd,he',spinPair_line] at h'
  exact h'

theorem pair_simple {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E)
    {U : Submodule ℂ V} (hu : spinStable A U) {x : BiSpin m n}
    (hx : x ≠ 0) (he : E x ∈ U) : LinearMap.range E ≤ U := by
  apply pair_first_span h hu
  by_contra hv
  obtain ⟨p,hp,hn⟩ := U.exists_dual_map_eq_bot_of_nmem hv inferInstance
  apply hx
  apply pair_detect
  intro z
  have hs : ∀ t : ℝ, p (A (spinSqueeze B z t) (E x)) = 0 := by
    intro t
    apply (Submodule.mem_bot ℂ).mp
    rw [← hn]
    exact ⟨_,hu _ _ he,rfl⟩
  have hl := pair_squeeze h p z x
  simp only [hs,mul_zero] at hl
  exact (mul_eq_zero.mp (tendsto_nhds_unique hl tendsto_const_nhds)).resolve_right hp

theorem pair_injective {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E) (he : E ≠ 0) :
    Function.Injective E := by
  apply (injective_iff_map_eq_zero E).2
  intro x hx
  by_contra hn
  have hb : spinStable A ⊥ := by rintro g y hy; simp [(Submodule.mem_bot ℂ).mp hy]
  have hz := pair_simple h hb hn ((Submodule.mem_bot ℂ).mpr hx)
  exact he (LinearMap.ext fun y => (Submodule.mem_bot ℂ).mp (hz (LinearMap.mem_range_self E y)))

#print axioms XuGap.NativeSchwartz.spinStable
#print axioms XuGap.NativeSchwartz.pair_stable
#print axioms XuGap.NativeSchwartz.pair_first_span
#print axioms XuGap.NativeSchwartz.pair_simple
#print axioms XuGap.NativeSchwartz.pair_injective
end XuGap.NativeSchwartz
