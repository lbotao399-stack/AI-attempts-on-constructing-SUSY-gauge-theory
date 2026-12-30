import SectorGap.TurnPair
import SectorGap.MicroPoint
import SectorGap.MicroRate

/-!
# A countable sequence of equal-time comparisons

Apply the energy estimate separately at each pair. Only after
intersecting those full-measure sets do we choose the functional
that reads the coefficient. Its constant can depend on the sector.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

open Turn

theorem dist_space {d : ℝ} (hd : 0 < d) : dist 0 (space d) = d := by
  simp [space, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hd]

theorem shape {d R : ℝ} (hd : 0 < d) (hr : d ≤ R) : ((0 : E4), space d) ∈ Shape 1 R := by
  have n : (0 : E4) ≠ space d := dist_pos.mp ((dist_space hd).symm ▸ hd)
  have p : ‖space d‖ = d := by simpa only [dist_zero_left] using dist_space hd
  exact ⟨n,(dist_space hd).trans_le hr,by rw [norm_zero,one_mul,dist_space hd]; exact hd.le,
    by rw [one_mul,dist_space hd,p]⟩

theorem zero_time (d : ℝ) : space d 0 = 0 := by
  simp [space,EuclideanSpace.single_apply]

def Sharp (T : Theory) (V W : T.L) : Prop :=
  ∃ (R δ C : ℝ) (k : ℕ) (c : ℝ → ℂ) (U : ℝ → T.L), 0 < R ∧ 0 < δ ∧ 0 ≤ C ∧
    (∀ ℓ : T.L →ₗ[ℂ] ℂ, ∃ B : ℝ, ∀ d, 0 < d → d ≤ R → ‖ℓ (U d)‖ ≤ B * d^((-4:ℝ)+δ)) ∧
    ∀ d, 0 < d → d ≤ R → At T V W (U d) 0 (space d) (c d) k (C*d^δ)

theorem compare (fp : FieldAtPoint) (pc : ProductsConverge) (loc : Localization)
    (h : Operators T) (hd : Decomposes D) {V W : T.L} (est : Sharp T (back T V) (back T W))
    {u v : ℕ → ℝ} {w z : ℕ → ℂ} {Z : D.Λ → ℕ → ℂ}
    (lt : ∀ q, u q < v q) (shrink : Tendsto (fun q => v q - u q) atTop (𝓝 0))
    (hw : ∀ q, ‖w q‖ ≤ (v q - u q)^4)
    (mix : ∀ q, Tendsto (reading T V W (u q) (v q)) atTop (𝓝 (z q)))
    (sec : ∀ᵐ a ∂D.μ, ∀ q, Tendsto (reading (D.F a).theory V W (u q) (v q))
      atTop (𝓝 (Z a q))) :
    ∀ᵐ a ∂D.μ, Tendsto (fun q => w q * (Z a q - z q)) atTop (𝓝 0) := by
  obtain ⟨R,δ,C,k,c,U,hr,hδ,hc,bound,pair⟩ := est
  let d := fun q => v q - u q
  have p (q) : 0 < d q := sub_pos.mpr (lt q)
  have all : ∀ᵐ a ∂D.μ, ∀ q, d q ≤ R →
      ‖Z a q - z q - (mean (D.F a).theory - mean T) (U (d q))‖ ≤ 2 * (C * d q^δ) := by
    rw [ae_all_iff]
    intro q
    by_cases le : d q ≤ R
    · have f := shifted_start (u q)
      have g := shifted_shrinks (u q) (v q)
      have one := difference fp pc loc h hd (V := back T V) (W := back T W)
        (Z := fun a => Z a q) (z := z q)
        (show (0 : E4) 0 = space (d q) 0 from (zero_time _).symm)
        (shape (p q) le).1 f g f
        (mul_nonneg hc (Real.rpow_nonneg (p q).le δ)) (pair _ (p q) le) (mix q)
        (sec.mono fun a ha => ha q)
      exact one.mono fun _ ha _ => ha
    · exact ae_of_all _ (fun _ e => (le e).elim)
  filter_upwards [all] with a ha
  obtain ⟨B,hb⟩ := bound (mean (D.F a).theory - mean T)
  have small : ∀ᶠ q in atTop, d q ≤ R := shrink.eventually_le_const hr
  exact vanish (x := fun q => Z a q - z q)
    (u := fun q => (mean (D.F a).theory - mean T) (U (d q))) (B := B)
    hδ hc p shrink hw (small.mono ha) (small.mono fun q hq => hb _ (p q) hq)

end SectorGap.Micro

#print axioms SectorGap.Micro.dist_space
#print axioms SectorGap.Micro.shape
#print axioms SectorGap.Micro.zero_time
#print axioms SectorGap.Micro.compare
