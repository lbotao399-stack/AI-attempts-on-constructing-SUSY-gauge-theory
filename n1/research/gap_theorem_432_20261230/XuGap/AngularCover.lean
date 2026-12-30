import XuGap.ExtremalSpan
import XuGap.NullChart
import XuGap.ShellDerivative
import XuGap.Subdivision

/-!
# Xu Appendix C.2. One finite angular cover

Every patch admits a finite basis of pure spin components.
Both the directions and the change-of-basis coefficients are
fixed before choosing the energy or the shell radius.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {m n : ℕ}

structure SpinSample (m n : ℕ) where
  z : Fin (m*n) → ℂ
  spans : ∀ X : SpinSlots m n, ∃ c : Fin (m*n) → ℂ,
    ∑ i, c i • extremal m n (z i) = X

def SpinSample.region (S : SpinSample m n) :=
  ⋂ i, {k : Momentum | ⟪k,nullChart (S.z i)⟫_ℝ ≠ 0}

theorem SpinSample.isOpen (S : SpinSample m n) : IsOpen S.region :=
  isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) continuous_const

theorem spin_cover (m n : ℕ) {k : Momentum} (hk : k ≠ 0) :
    k ∈ ⋃ S : SpinSample m n, S.region := by
  obtain ⟨z,hz,h⟩ := extremal_finite m n (nullChart_open k) (nullChart_nonempty hk)
  exact Set.mem_iUnion.mpr ⟨⟨z,h⟩,Set.mem_iInter.mpr fun i => hz i⟩

theorem angular_cover (m n : ℕ) (χ : CompactTransfer) (ho : 0 ∉ tsupport χ.f) :
    ∃ (r : ℕ) (g : Fin r → CompactTransfer) (S : Fin r → SpinSample m n),
      (∀ i, tsupport (g i).f ⊆ tsupport χ.f ∩ (S i).region) ∧
      ∀ x, ∑ i, (g i).f x = χ.f x := by
  apply smooth_subdivision χ _ SpinSample.isOpen
  intro k hk
  exact spin_cover m n (fun hz => ho (hz ▸ hk))

theorem schwartz_sum_eval {r : ℕ} (f : Fin r → 𝓢(Momentum, ℂ)) (x : Momentum) :
    (∑ i, f i) x = ∑ i, f i x := by
  let L : 𝓢(Momentum, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum L _ _

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem shellRead_pieces {A : Momentum → Y} (ha : RegularBand A) (τ : ℝ)
    {r : ℕ} (χ : CompactTransfer) (g : Fin r → CompactTransfer)
    (h : ∀ x, ∑ i, (g i).f x = χ.f x) :
    shellRead χ.test τ A = ∑ i, shellRead (g i).test τ A := by
  have he : χ.test = ∑ i, (g i).test := by
    apply SchwartzMap.ext
    intro x
    rw [schwartz_sum_eval]
    exact (h x).symm
  have hi : inverseKernel χ.test = ∑ i, inverseKernel (g i).test := by
    rw [he]
    unfold inverseKernel
    rw [map_sum]
  unfold shellRead
  simp_rw [hi,schwartz_sum_eval,Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => ha.integrable (inverseKernel (g i).test) τ]

def spinRead (A : SpinSlots m n →ₗ[ℂ] Momentum → Y) (h : ∀ X, RegularBand (A X))
    (χ : CompactTransfer) (τ : ℝ) : SpinSlots m n →ₗ[ℂ] Y where
  toFun X := shellRead χ.test τ (A X)
  map_add' X W := by
    unfold shellRead
    simp only [map_add,Pi.add_apply,smul_add]
    exact integral_add ((h X).integrable _ τ) ((h W).integrable _ τ)
  map_smul' z X := by
    unfold shellRead
    simp only [map_smul,Pi.smul_apply,smul_comm _ z,integral_smul,RingHom.id_apply]

theorem angular_estimate {α : Type*} (A : α → SpinSlots m n →ₗ[ℂ] Momentum → Y)
    (ha : ∀ p X, RegularBand (A p X)) (τ M : α → ℝ)
    (χ : CompactTransfer) (ho : 0 ∉ tsupport χ.f)
    (hb : ∀ (g : CompactTransfer), tsupport g.f ⊆ tsupport χ.f → ∀ z : ℂ,
      (∀ k ∈ tsupport g.f, ⟪k,nullChart z⟫_ℝ ≠ 0) → ∃ K : ℝ, ∀ p,
        ‖shellRead g.test (τ p) (A p (extremal m n z))‖ ≤ K * M p)
    (X : SpinSlots m n) :
    ∃ C : ℝ, ∀ p, ‖shellRead χ.test (τ p) (A p X)‖ ≤ C * M p := by
  obtain ⟨r,g,S,hg,he⟩ := angular_cover m n χ ho
  choose c hc using fun i => (S i).spans X
  have b (i : Fin r) (j : Fin (m*n)) :=
    hb (g i) (fun _ h => (hg i h).1) ((S i).z j)
      (fun k hk => Set.mem_iInter.mp (hg i hk).2 j)
  choose K hK using b
  refine ⟨∑ i, ∑ j, ‖c i j‖ * K i j,fun p => ?_⟩
  rw [shellRead_pieces (ha p X) (τ p) χ g he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact extremal_estimate (hc i) (spinRead (A p) (ha p) (g i) (τ p))
    (K := K i) (M := M p) (fun j => hK i j p)

end XuGap
