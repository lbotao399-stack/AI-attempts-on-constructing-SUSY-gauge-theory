import LocalBounds.ActualStrong
import LocalBounds.ActualFamily

/-!
# C2 for actual chosen operators

Both columns converge in H on each fixed exterior band. This identifies
the product between two exterior cuts. No common rate in the family
parameter and no uniform bound on the unprojected columns are needed.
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
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

theorem Compose.site_conjugate (j : ℕ) : Chart.conjugateTest (siteTest j) = siteTest j := by
  ext1 t
  rw [Chart.conjugate_value,siteTest,timeDilate_apply _ (by positivity)]
  change conj ((2:ℝ)^j • (innerTime.normed volume (2^j*t) : ℂ)) = _
  rw [Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  rfl

theorem Compose.site_dagger (P : Point s) (j : ℕ) :
    (siteRead g pos P j 0).dagger = siteRead g pos (oppositePoint P) j 0 := by
  apply Subtype.ext
  have a := Chart.pair (Chart.line 0) g pos (A:=P) (B:=oppositePoint P)
    (fun _ _ => rfl) (siteTest j)
  rw [site_conjugate] at a
  exact (siteRead g pos P j 0).pair.unique a

theorem Compose.actual_product (hA : cutGrowth s A M n) (hB : cutGrowth s B M n)
    (he : 0 < e) (u v : H) :
    Tendsto (fun j => ⟪u,cutAt s e (siteRead g pos (actualPoint hA) j 0 *
      siteRead g pos (actualPoint hB) j 0) v⟫_ℂ) atTop (𝓝 ⟪u,cutAt s e (A*B) v⟫_ℂ) := by
  have ha (x y : D) :
      (oppositePoint (actualPoint hA)).regular.form x y = ⟪x,A.dagger.act y⟫_ℂ := by
    rw [Point.regular_dual (A:=actualPoint hA) (fun _ _ => rfl),actual_regular m,
      inner_conj_symm,A.pair]
  have la := strong_smear g pos A.dagger ha he (s.cut.core_fixed he.le u)
  have lb := strong_smear g pos B (actual_regular m hB) he (s.cut.core_fixed he.le v)
  have eq (C E : Ops D) : ⟪u,cutAt s e (C*E) v⟫_ℂ =
      ⟪(C.dagger.act (s.cut.core he.le u) : H),(E.act (s.cut.core he.le v) : H)⟫_ℂ := by
    rw [word_matrix s he]
    have h := C.dagger.pair
    rw [Ops.involution] at h
    exact (h _ _).symm
  rw [eq]
  refine (la.inner (𝕜:=ℂ) lb).congr fun j => ?_
  rw [eq,site_dagger]

include g pos in
theorem Compose.actual_bounds {K : Type*} {A : K → Bool → Ops D} {p : K → Bool → Bool}
    (hM : 0 ≤ M) (h : ∀ k i, cutGrowth s (A k i) M n)
    (loc : ∀ k, windowLocal m (A k) (p k)) :
    ∃ (d : ℕ) (C : ℝ), ∀ k, cutGrowth s (A k false * A k true) C d := by
  obtain ⟨d,C,hC⟩ := convolved_bounds g pos hM h loc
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
      (actual_product g pos (h k false) (h k true) he u v)
  rw [← a]
  exact le_of_tendsto hU.norm (Eventually.of_forall ((hC k).2 e he).2)

#print axioms XuGap.Compose.site_conjugate
#print axioms XuGap.Compose.site_dagger
#print axioms XuGap.Compose.actual_product
#print axioms XuGap.Compose.actual_bounds
end XuGap
