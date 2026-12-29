import D4Bridge.BlockSelection

/-! Index all nonzero tensor maps homogeneous for the measured grading. The index records maps, so equivalent copies may have arbitrary multiplicity. -/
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
abbrev pairIndex (F : PointMultiplet Z.fields.susy V τ) (B : SpinKinematics Z.action)
    (A : Λ →* Module.End ℂ V) :=
  {k : Σ m n : ℕ, Bool × (BiSpin m n →ₗ[ℂ] V) //
    pairLaw B A k.2.2.2 ∧ k.2.2.2 ≠ 0 ∧ ∀ x, SingleParity F k.2.2.1 (k.2.2.2 x)}

abbrev pairPlaces (k : pairIndex F B A) :=
  Fin (k.val.1 + 1) × Fin (k.val.2.1 + 1)

abbrev pairMap (k : pairIndex F B A) : BiSpin k.val.1 k.val.2.1 →ₗ[ℂ] V := k.val.2.2.2

def pairVectors (k : pairIndex F B A) (i : pairPlaces k) : V :=
  pairMap k (Pi.basisFun ℂ _ i)

theorem pair_independent (k : pairIndex F B A) : LinearIndependent ℂ (pairVectors k) := by
  exact (Pi.basisFun ℂ (pairPlaces k)).linearIndependent.map' (pairMap k)
    (LinearMap.ker_eq_bot.mpr (pair_injective k.property.1 k.property.2.1))

theorem pair_range (k : pairIndex F B A) :
    Submodule.span ℂ (range (pairVectors k)) = LinearMap.range (pairMap k) := by
  let b := Pi.basisFun ℂ (pairPlaces k)
  change Submodule.span ℂ (range (pairMap k ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]

theorem block_stable (s : Set (pairIndex F B A)) : spinStable A (blockSpan pairVectors s) := by
  intro g v hv
  unfold blockSpan at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k,i⟩,hk,rfl⟩ := hx
    have hl := block_inclusion pairVectors (show k ∈ s from hk)
    rw [pair_range] at hl
    exact hl (pair_stable k.property.1 g _ (LinearMap.mem_range_self (pairMap k) _))
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem pair_selection (F : PointMultiplet Z.fields.susy V τ)
    (B : SpinKinematics Z.action) (A : Λ →* Module.End ℂ V) :
    ∃ s : Set (pairIndex F B A),
      LinearIndepOn ℂ (blockVectors pairVectors) (blockSlots pairPlaces s) ∧
      ∀ k : pairIndex F B A, LinearMap.range (pairMap k) ≤ blockSpan pairVectors s := by
  simp_rw [← pair_range]
  apply block_select pair_independent
  intro s i
  rw [pair_range]
  exact (pair_alternative i.property.1 (block_stable s)).imp_right (fun h => h.symm)

#print axioms XuGap.NativeSchwartz.pairIndex
#print axioms XuGap.NativeSchwartz.pairPlaces
#print axioms XuGap.NativeSchwartz.pairMap
#print axioms XuGap.NativeSchwartz.pairVectors
#print axioms XuGap.NativeSchwartz.pair_independent
#print axioms XuGap.NativeSchwartz.pair_range
#print axioms XuGap.NativeSchwartz.block_stable
#print axioms XuGap.NativeSchwartz.pair_selection
end XuGap.NativeSchwartz
