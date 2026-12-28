import XuGap.CutRemainder

/-!
# Reconciling the orders of all local summands and the OPE error

The error is first reconstructed at its original order. A common
higher order covers the whole finite table, with no change to the
radius exponent of the error.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {c : ℝ} {m n : ℕ} {s v : V}
variable {C} {M : ℝ → ℝ → H →L[ℂ] H} {K : ℝ → V} {δ b t : ℝ}
variable (a : Fin n → ℝ → ℂ) (P : Fin n → V)
    (cᵢ : ∀ i t, 0 ≤ t → IntervalIntegrable (a i) volume 0 t)
    (local_sum : ∀ t, K t = ∑ j, a j t • P j)

variable {d : ℕ} {U : Fin n → H →L[ℂ] H}

theorem MultipletChart.restore_sum (C : MultipletChart Z F)
    (e : ∀ j c, 0 < c → J.restore d (U j) c = C.full (P j) c) (hc : 0 < c) :
    J.restore d (∑ j, a j t • U j) c = C.full (∑ j, a j t • P j) c := by
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,e _ _ hc]

include cᵢ local_sum in
theorem CutRemainder.short (h : CutRemainder C M K) (g : AnnularCuts J M) :
    Nonempty (ShortExpansion J M) := by
  obtain ⟨m,R,b,δ,hd,hr⟩ := h.witness g
  obtain ⟨d,he,U,hu⟩ := C.table_kernel m P
  refine ⟨d,n,a,U,fun t => J.lower (d-m) (R t),cᵢ,⟨b,δ,hd,?_⟩,?_⟩
  · filter_upwards [hr] with t ht
    exact (J.lower_cost _ _).trans ht.1
  filter_upwards [hr] with t ht
  intro c hc
  rw [ht.2 _ hc,local_sum,map_add,Pi.add_apply,J.raise_to _ he hc,
    C.restore_sum a P hu hc]

#print axioms XuGap.MultipletChart.restore_sum
#print axioms XuGap.CutRemainder.short

end XuGap
