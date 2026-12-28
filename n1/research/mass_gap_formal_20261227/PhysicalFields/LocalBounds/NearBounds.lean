import LocalBounds.NearFamily
import LocalBounds.SmallProduct

/-!
# Full products in shrinking windows

For a fixed window we read the shifted subsequence of the actual
strong limit. Convergence is used before taking the limit in the
radius, and no uniform prefactor in the radius is claimed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

variable {A' B' : Ops D}

variable {k₀ : ℕ}
include g pos in
theorem Compose.near_actual {K : Type*} {A : K → Bool → Ops D} {p : K → Bool → Bool}
    (hM : 0 ≤ M) (h : ∀ k i, cutGrowth s (A k i) M n)
    (loc : ∀ k, nearLocal k₀ m (A k) (p k)) :
    ∃ (d : ℕ) (C : ℝ), ∀ k, cutGrowth s (A k false * A k true) C d := by
  obtain ⟨d,C,hC⟩ := near_bounds g pos hM h loc
  refine ⟨d,C,fun k => ⟨(hC k).1,?_⟩⟩
  intro e he
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete ((hC k).2 e he).1
  have a : U = cutAt s e (A k false * A k true) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    have L : Continuous (fun W : OpH => ⟪u,W v⟫_ℂ) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    exact tendsto_nhds_unique ((L.tendsto U).comp hU)
      ((actual_product g pos (h k false) (h k true) he u v).comp
        (show Tendsto (fun j : ℕ => k₀+j) atTop atTop from
          by simpa only [add_comm] using tendsto_add_atTop_nat k₀))
  rw [← a]
  exact le_of_tendsto hU.norm (Eventually.of_forall ((hC k).2 e he).2)


variable {N : ℝ} {d : ℕ} {ι : Type*} {l : Filter ι} {P Q : ι → Ops D} {c : ι → ℂ}

def Compose.nearPair (k₀ : ℕ) (m : Motion s) (a b : Bool) (A B : Ops D) :=
  ∀ t : ℝ, |t| < rayFloor k₀/4 → ∀ u : ℝ, |u| < rayFloor k₀/4 →
    translateOp m (t • basis 0) A * translateOp m (u • basis 0) B =
      gradePhase a b • (translateOp m (u • basis 0) B * translateOp m (t • basis 0) A)

include g pos in
theorem Compose.near_eventual (h : ∀ᶠ k in l, cutGrowth s (P k) M n)
    (j : ∀ᶠ k in l, cutGrowth s (Q k) N d)
    (w : ∀ᶠ k in l, nearPair k₀ m a b (P k) (Q k)) :
    ∃ (p : ℕ) (C : ℝ), ∀ᶠ k in l, cutGrowth s (P k * Q k) C p := by
  let K := {k // cutGrowth s (P k) M n ∧ cutGrowth s (Q k) N d ∧ nearPair k₀ m a b (P k) (Q k)}
  let X (k : K) (i : Bool) := if i then Q k.val else P k.val
  let par (_ : K) (i : Bool) := if i then b else a
  have bnd : ∀ k i, cutGrowth s (X k i) (max 0 (max M N)) (max n d) := by
    intro k i
    cases i
    · exact enlarge_growth k.property.1 ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
    · exact enlarge_growth k.property.2.1 ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)
  have win (k : K) : nearLocal k₀ m (X k) (par k) := by
    intro i j hn t ht u hu
    cases i <;> cases j
    · exact False.elim (hn rfl)
    · exact k.property.2.2 t ht u hu
    · exact phase_reverse (k.property.2.2 u hu t ht)
    · exact False.elim (hn rfl)
  obtain ⟨p,C,hC⟩ := near_actual (g:=g) pos (le_max_left _ _) bnd win
  refine ⟨p,C,?_⟩
  filter_upwards [h,j,w] with k hk jk wk
  exact hC ⟨k,hk,jk,wk⟩

include g pos in
theorem Compose.near_vanish (h : ∀ᶠ k in l, cutGrowth s (P k) M n)
    (j : ∀ᶠ k in l, cutGrowth s (Q k) N d)
    (w : ∀ᶠ k in l, nearPair k₀ m a b (P k) (Q k))
    (hc : Tendsto c l (𝓝 0)) (u v : D) :
    Tendsto (fun k => c k * ⟪u,(P k * Q k).act v⟫_ℂ) l (𝓝 0) := by
  obtain ⟨_,_,hC⟩ := near_eventual (g:=g) pos h j w
  exact vanish_form m hC hc u v

#print axioms XuGap.Compose.near_actual
#print axioms XuGap.Compose.near_eventual
#print axioms XuGap.Compose.near_vanish
end XuGap
