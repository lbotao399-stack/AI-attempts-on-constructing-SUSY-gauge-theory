import FieldFamily
import FieldOrdered
import ParityUniform

/-! # Reflection estimate on one fixed family of continuum tests -/
namespace Paper.Reflection
open Occupied Filter
open scoped ComplexOrder Topology
noncomputable section
universe u
variable {ι : Type u} [Fintype ι] {k : ι → ℕ} (m : ∀ i, Fin (k i) → Field)
    (f : ∀ i, (Fin (k i) → Space) → ℂ)

theorem familyWeight_sum {N : ℕ+} {a : ℝ} {B : ι → ℝ}
    (h : ∀ i, ∑ x : Fin (k i) → Lattice N,
      ‖(a:ℂ)^(4*k i)* f i (fun j => position a (x j))‖ ≤ B i) :
    ∑ x ∈ familySupport f a N, ‖familyWeight f a x‖ ≤ ∑ i, B i := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun p _ _ => norm_nonneg (familyWeight f a p))).trans ?_
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ => h i

def familyBlock {N : ℕ+} (a : ℝ) (Z : Matrix Field Field ℂ) (b : Bool) :
    GaugeField (N*2) → Grassmann N :=
  fieldProductsPair (opposite N) Z (parityBlock (familySupport f a N) (familyWord m) b)
    (familyWord m) (fun p => ContinuousMap.const _ (familyWeight f a p)) b

theorem family_sign (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (a β : ℕ → ℝ) (w : SU2 → ℝ) (hw : IsCutoff w)
    (Z : ℕ → Matrix Field Field ℂ) (p d q : ℕ) {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hV : ∀ᶠ j in atTop,
      let V := massPartition (opposite (n j)) (stripPath (weightLaw (wilsonFamily (n j) (β j) hw)) 1)
      let t := (((n j).val:ℝ)^d)⁻¹
      2*t*_root_.deriv V t ≤ V t)
    (hs : ∀ᶠ j in atTop, Even (n j).val ∧ 0 < a j ∧
      (∀ i, positiveWindow (n j) (a j) (f i)) ∧
      (∀ z i : Field, ¬ (z.fermionic ↔ i.fermionic) → Z j z i = 0) ∧
      (∀ z, ∑ i, ‖Z j z i‖ ≤ R * ((n j).val:ℝ)^p))
    (hB : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop,
      ∑ x ∈ familySupport f (a j) (n j), ‖familyWeight f (a j) x‖ ≤ A)
    (hr : ∀ᶠ j in atTop, ∀ b : Bool, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites (n j),
      ‖stripResponse (β j) hw (familyBlock m f (a j) (Z j) b) x t‖ ≤
        C * Real.log ((n j).val:ℝ)^q / ((n j).val:ℝ)^4) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ z : ℂ, 0 ≤ z ∧
      ‖z - expectation (β j) w (pairedFamily (N:=n j) (Z j) m f (a j))‖ < ε := by
  intro ε hε
  obtain ⟨A,hA,hc⟩ := hB
  let K := Finset.univ.sup k
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hp := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((2*(0+(p+d)*K)+d+9:ℕ):ℝ))
  filter_upwards [hs,hc,hV,hr,hp,
    gradedFieldProducts_sign_uniform.{u} n hn K q hA hR hC hε] with j hj hcj hv hrj hpj he
  obtain ⟨hne,ha,hf,hZ,hrow⟩ := hj
  obtain ⟨hm,hm1,hd⟩ := inverse_power_mass (n j) d
  refine he hne (β j) hw p 0 d _ hm hm1 hd hpj hv (Z j) (familySupport f (a j) (n j))
    (familyWord m) (fun i => ContinuousMap.const _ (familyWeight f (a j) i))
    hZ ?_ (fun _ _ _ _ _ => rfl) ?_ ?_ hrow hrj
  · intro i hi y hy
    have hh := familySupport_positive m f (a j) ha hf i hi y hy
    omega
  · intro i _
    simp only [familyWord,siteWord,List.length_ofFn]
    exact Finset.le_sup (f:=k) (Finset.mem_univ i.1)
  · intro U
    rw [pow_zero,mul_one]
    exact hcj

end
end Paper.Reflection
