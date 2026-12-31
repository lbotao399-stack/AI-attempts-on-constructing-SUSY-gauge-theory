import ActualProductPointWeights432
import TargetReconstruction.Rotation.BigFlux

/-! Original exterior angular-shell Ward provider. The smooth radial
outer cutoff may be any compact one near the actual word. The
conserved, symmetric stress and literal local contacts determine its
charge exactly, before any large-distance limit. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Matrix Paper Complex MeasureTheory Filter Flux.Bump Rotation.Boxes
open scoped Topology ContDiff BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {o : Ops V} {G : Points V} {k : ℕ}

/-- No flux from a compact test identically zero near every actual
insertion. No boundary/contact term can be dropped here: the zero
neighborhood makes the multiplied angular current genuinely smooth. -/
theorem actual_charge_zero_away {x : Fin k → Space} {f : Space → ℝ}
    {U : Fin 4 → Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hz : ∀ j, f =ᶠ[𝓝 (x j)] 0)
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) :
    charge f U = 0 := by
  have he : div (fun μ => f • U μ) = density f U := by
    funext p
    exact div_mul hf hz hu hd p
  obtain ⟨_,hzero⟩ := div_zero (fun μ => smooth_mul (hu μ) hf hz)
    (fun _ => hc.smul_right)
  unfold charge
  rw [← he,hzero,neg_zero]

/-- Integrability of the angular density for a compact exterior
test constant on a neighborhood of each insertion. -/
theorem actual_outer_density_integrable {x : Fin k → Space} {f : Space → ℝ}
    {U : Fin 4 → Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hconst : ∀ j, ∃ a : ℝ, f =ᶠ[𝓝 (x j)] (fun _ => a))
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p) :
    Integrable (density f U) :=
  integrable_finsetSum _ fun μ _ => integrable_term hf hc hconst hu μ

/-- Exact conservation identity for a smooth enclosing cutoff and
the sum of all one-insertion cutoffs. This is original
ScheduleSymmetry Lemma1, not an extra global Ward assumption. -/
theorem actual_outer_charge_sum {x : Fin k → Space} {f : Space → ℝ}
    {U : Fin 4 → Space → ℂ} {b : Fin k → Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hone : ∀ j, f =ᶠ[𝓝 (x j)] 1)
    (hb : ∀ i, Cut x i (b i))
    (hu : ∀ μ p, p ∉ Set.range x → ContDiffAt ℝ ∞ (U μ) p)
    (hd : ∀ p ∉ Set.range x, div U p = 0) :
    charge f U = ∑ i, charge (b i) U := by
  let g : Space → ℝ := fun p => f p - ∑ i, b i p
  have hs : ContDiff ℝ ∞ (fun p => ∑ i, b i p) :=
    ContDiff.sum fun i _ => (hb i).smooth
  have hgc : ContDiff ℝ ∞ g := hf.sub hs
  have hsc (a : Finset (Fin k)) : HasCompactSupport (fun p => ∑ i ∈ a, b i p) := by
    induction a using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Space → ℝ))
    | insert i a hi ih =>
      simpa only [Finset.sum_insert hi] using (hb i).compact.add ih
  have hgs : HasCompactSupport g := hc.sub (hsc Finset.univ)
  have hgz (j : Fin k) : g =ᶠ[𝓝 (x j)] 0 := by
    have ha : ∀ᶠ p in 𝓝 (x j), ∀ i, b i p = if j=i then 1 else 0 := by
      apply eventually_all.mpr
      intro i
      by_cases e : j=i
      · subst i
        simpa using (hb j).one
      simpa [e] using (hb i).zero j e
    filter_upwards [ha,hone j] with p hp hfp
    simp [g,hp,hfp]
  have hz := actual_charge_zero_away hgc hgs hgz hu hd
  have he (p : Space) : density g U p =
      density f U p - ∑ i, density (b i) U p := by
    have hder : fderiv ℝ g p = fderiv ℝ f p - ∑ i, fderiv ℝ (b i) p := by
      unfold g
      rw [fderiv_fun_sub (hf.differentiable (by simp) p)
        (hs.differentiable (by simp) p),
        fderiv_fun_sum (fun i _ => (hb i).smooth.differentiable (by simp) p)]
    simp only [density,hder,sub_apply,sum_apply,sub_smul,Finset.sum_sub_distrib,
      Finset.sum_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
  have hi := actual_outer_density_integrable hf hc (fun j => ⟨1,hone j⟩) hu
  have hj (i : Fin k) := (hb i).integrable hu
  have hsint := integrable_finsetSum (s:=Finset.univ) (fun i _ => hj i)
  unfold charge at hz ⊢
  simp only [he] at hz
  rw [integral_sub hi hsint,integral_finsetSum _ (fun i _ => hj i)] at hz
  simp only [Finset.sum_neg_distrib]
  rw [sub_eq_zero.mp (neg_eq_zero.mp hz)]

/-- Exact point identity for the actual smooth enclosing shell,
including every local spin contact and the scalar number term.
Only local StressLaws and pre-rotation point regularity appear. -/
theorem actual_full_shell_point (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (ρ σ : Fin 4) (x : Fin k → Space) (u : Fin k → V)
    (hx : Function.Injective x) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hone : ∀ j, f =ᶠ[𝓝 (x j)] 1) :
    charge f (centered G T ρ σ x u 0) =
      infinitesimal G S ρ σ x u + numbers G n ρ σ x u := by
  classical
  let r : ℝ := 1 + ∑ i : Fin k, ∑ μ : Fin 4, |x i μ|
  have hr (i : Fin k) (μ : Fin 4) : |x i μ| < r := by
    have hh : |x i μ| ≤ ∑ ν : Fin 4, |x i ν| :=
      Finset.single_le_sum (fun ν _ => abs_nonneg (x i ν)) (Finset.mem_univ μ)
    have hi : ∑ ν : Fin 4, |x i ν| ≤ ∑ j : Fin k, ∑ ν : Fin 4, |x j ν| :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun ν _ => abs_nonneg (x j ν))
        (Finset.mem_univ i)
    dsimp [r]
    linarith
  choose b hb hbox using cut_exists hx hr
  rw [actual_outer_charge_sum hf hc hone hb (centered_smooth h hx ρ σ 0)
    (centered_div h l hx ρ σ 0)]
  exact sum_charge h l hx hb ρ σ

/-- Global number term is NOT silently erased. The actual centered
one-word outer identity has already supplied n=0. -/
theorem actual_numbers_zero (n : Fin 4 → Fin 4 → V → ℂ)
    (hn : ∀ ρ σ u, n ρ σ u = 0)
    (ρ σ : Fin 4) (x : Fin k → Space) (u : Fin k → V) :
    numbers G n ρ σ x u = 0 := by
  cases k <;> simp [numbers,hn]

/-- The actual outer radial shell limit is now enough for the exact
integrated original angular Ward at a fixed product bump. Fubini
and exterior integrability identify this expression with original
HigherProjection (11) on the same physical word. No limit in the
mollifier radius is taken here. -/
theorem actual_smeared_global_angular_ward
    (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (hn : ∀ ρ σ u, n ρ σ u = 0)
    (ρ σ : Fin 4) (u : Fin k → V)
    (w : (Fin k → Space) → ℝ)
    (f : ℕ → Space → ℝ)
    (hf : ∀ r, ContDiff ℝ ∞ (f r))
    (hc : ∀ r, HasCompactSupport (f r))
    (hcover : ∀ᶠ r in atTop, ∀ y, w y ≠ 0 →
      Function.Injective y ∧ ∀ j, f r =ᶠ[𝓝 (y j)] 1)
    (houter : Tendsto (fun r => ∫ y, (w y : ℂ) *
      charge (f r) (centered G T ρ σ y u 0)) atTop (𝓝 0)) :
    (∫ y, (w y : ℂ) * infinitesimal G S ρ σ y u) = 0 := by
  have he : (fun r => ∫ y, (w y : ℂ) *
      charge (f r) (centered G T ρ σ y u 0)) =ᶠ[atTop]
      (fun _ : ℕ => ∫ y, (w y : ℂ) * infinitesimal G S ρ σ y u) := by
    filter_upwards [hcover] with r hr
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : w y = 0
      · simp [hy]
      · obtain ⟨hy',hnear⟩ := hr y hy
        rw [actual_full_shell_point h T S n l ρ σ y u hy' (hf r) (hc r) hnear,
          actual_numbers_zero (G := G) n hn ρ σ y u,add_zero]
  have ht := houter.congr' he
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- A one-point correlation is translation invariant even before
rotations. The spin output is centered. Thus the literal Nodes
infinitesimal for one point vanishes identically. -/
theorem actual_single_infinitesimal_zero (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (ρ σ : Fin 4) (x : Fin 1 → Space) (u : Fin 1 → V) :
    infinitesimal G S ρ σ x u = 0 := by
  have hx : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
  have hd (μ : Fin 4) :
      deriv (fun t : ℝ => G 1 (Function.update x 0
        (x 0 + t • EuclideanSpace.single μ 1)) u) 0 = 0 := by
    have he (t : ℝ) : Function.update x 0 (x 0+t • EuclideanSpace.single μ 1) =
        fun j => x j+t • EuclideanSpace.single μ 1 := by
      funext j
      have hj : j=0 := Subsingleton.elim _ _
      simp [hj]
    simp only [he, h.translation 1 _ x u hx, deriv_const]
  have hu : Function.update u 0 (S ρ σ (u 0)) =
      fun _ => S ρ σ (u 0) := by
    funext j
    have hj : j=0 := Subsingleton.elim _ _
    simp [hj]
  simp only [infinitesimal,Fin.sum_univ_one,hd,mul_zero,sub_self,zero_add,hu,
    l.mean]

/-- The number on a centered one-word is forced to vanish by the
same actual outer limit, not by imposing an additional number
assumption. -/
theorem actual_single_number_zero
    (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (ρ σ : Fin 4) (v : V)
    (w : (Fin 1 → Space) → ℝ) (hmass : ∫ y, w y = 1)
    (f : ℕ → Space → ℝ)
    (hf : ∀ r, ContDiff ℝ ∞ (f r))
    (hc : ∀ r, HasCompactSupport (f r))
    (hcover : ∀ᶠ r in atTop, ∀ y, w y ≠ 0 →
      Function.Injective y ∧ ∀ j, f r =ᶠ[𝓝 (y j)] 1)
    (houter : Tendsto (fun r => ∫ y, (w y : ℂ) *
      charge (f r) (centered G T ρ σ y (fun _ => v) 0)) atTop (𝓝 0)) :
    n ρ σ v = 0 := by
  have he : (fun r => ∫ y, (w y : ℂ) *
      charge (f r) (centered G T ρ σ y (fun _ => v) 0)) =ᶠ[atTop]
      (fun _ : ℕ => n ρ σ v) := by
    filter_upwards [hcover] with r hr
    have hh : (∫ y, (w y : ℂ) * n ρ σ v) = n ρ σ v := by
      rw [integral_mul_const,integral_ofReal,hmass]
      simp
    rw [← hh]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : w y = 0
      · simp [hy]
      · obtain ⟨hy',hnear⟩ := hr y hy
        rw [actual_full_shell_point h T S n l ρ σ y (fun _ => v) hy'
            (hf r) (hc r) hnear,
          actual_single_infinitesimal_zero h T S n l ρ σ y (fun _ => v),
          zero_add]
        simp [numbers,h.empty]
  exact tendsto_nhds_unique tendsto_const_nhds (houter.congr' he)

/-- This is the precise original exterior operand, before global
angular Ward: HigherProjection (11) on an actual compact product
of selected fields at an arbitrary fixed finite radius q.
The actual source has an enclosing radial family f_r, not a
reconstructed high-field orbit. -/
def ActualOriginalOuterLimit (G : Points V) (T : Fin 4 → Fin 4 → V) : Prop :=
  ∀ ρ σ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x →
    ∀ (R : ℕ → ℝ) (hp : ∀ q,0<R q) (hl : Tendsto R atTop (𝓝 0)),
      (∀ q i j, i ≠ j → 2*R q < dist (x i) (x j)) →
      ∀ q, ∃ f : ℕ → Space → ℝ,
        (∀ r, ContDiff ℝ ∞ (f r)) ∧ (∀ r, HasCompactSupport (f r)) ∧
        (∀ᶠ r in atTop, ∀ y,
          (actualBumpPointWeights x R hp hl).weight q y ≠ 0 →
          Function.Injective y ∧ ∀ j, f r =ᶠ[𝓝 (y j)] 1) ∧
        Tendsto (fun r => ∫ y,
          ((actualBumpPointWeights x R hp hl).weight q y : ℂ) *
          charge (f r) (centered G T ρ σ y u 0)) atTop (𝓝 0)

/-- Complete original shell-to-Euclidean route on the named source:
outer limit supplies all numbers and exact integrated global Ward,
local stress supplies the finite contacts, and the actual product
bump source supplies convergence to point invariance. -/
theorem euclideanFromActualOriginalOuterLimit (h : RightAngles o G)
    (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V)
    (n : Fin 4 → Fin 4 → V → ℂ) (l : StressLaws o G T S n)
    (source : ActualOriginalOuterLimit G T) : Euclidean o G := by
  have hn (ρ σ : Fin 4) (v : V) : n ρ σ v = 0 := by
    let x : Fin 1 → Space := fun _ => 0
    have hx : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨R,hp,hl,hs⟩ := actualSeparatedRadiusSequence x hx
    obtain ⟨f,hf,hc,hcover,houter⟩ :=
      source ρ σ 1 x (fun _ => v) hx R hp hl hs 0
    exact actual_single_number_zero h T S n l ρ σ v
      ((actualBumpPointWeights x R hp hl).weight 0)
      ((actualBumpPointWeights x R hp hl).mass 0) f hf hc hcover houter
  apply euclideanFromActualOriginalAllSeparated h T S n l
  intro ρ σ _ k x u hx R hp hl hs q
  obtain ⟨f,hf,hc,hcover,houter⟩ := source ρ σ k x u hx R hp hl hs q
  exact actual_smeared_global_angular_ward h T S n l hn ρ σ u
    ((actualBumpPointWeights x R hp hl).weight q) f hf hc hcover houter

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_charge_zero_away
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_outer_charge_sum
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_full_shell_point
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_smeared_global_angular_ward
#print axioms TargetReconstruction.Rotation.ActualOriginal.actual_single_number_zero
#print axioms TargetReconstruction.Rotation.ActualOriginal.euclideanFromActualOriginalOuterLimit
