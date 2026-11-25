-- SPDX-License-Identifier: Apache-2.0
import OctoberGradeFour

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.Lattice YM.RG YM.Bid YM.Extra.Histories YM.SharpGram YM.Labels
open YM.UVNext.FreeStress
open scoped BigOperators

private theorem bond_grade {G : Gauge} (p q : Place 0) :
    bond (G := G) p q (d := 4) (by decide) ∈ Grade (4, 2) := by
  have linear (u : Place 0) (i : G.ColorIndex) :
      MvPolynomial.IsWeightedHomogeneous bidegree (mono u i) (2,1) :=
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun (k : Fin (Labels.dim G 0)) _ =>
      (MvPolynomial.isWeightedHomogeneous_X ℂ bidegree (⟨0,k⟩ : Key G)).C_mul _)
  change MvPolynomial.IsWeightedHomogeneous bidegree (tape (G := G) p q) (4,2)
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun i _ => (linear p i).mul (linear q i))

theorem four_bidegree {G : Gauge} (hG : G.Simple) (F : Frame G 4) (j : F.Index)
    (hj : j ≠ 0) : F.grades j = (4,2) := by
  classical
  by_contra different
  have zero (p q : Place 0) :
      F.coords (bond (G := G) p q (d := 4) (by decide)) j = 0 :=
    F.power_coefficient j (Ne.symm different) (bond_grade p q)
  obtain ⟨c,f,expansion⟩ := span_four hG (F.basis j)
  have vanishes : F.coords (F.basis j) j = 0 := by
    rw [expansion]
    simp [map_sum, Finset.sum_apply, Labels.Frame.e0, hj, zero]
  simp [F.coords_basis] at vanishes

theorem four_core {G : Gauge} (hG : G.Simple) {F : Frame G 4} {T : Heading F}
    {f c : ℝ} (diag : ThresholdDiagonal F T f c) (L : Side) (x : F.Coeff) :
    F.core (T.leads L x) = (((c / f : ℝ) : ℂ)^2) • F.core x := by
  ext j
  by_cases hj : j = 0
  · simp [hj, Labels.Frame.core]
  · have grade := four_bidegree hG F j hj
    have he : (F.grades j).1 = 4 := congrArg Prod.fst grade
    have h := grade_four_coordinate hG diag L x j he
    simpa [Labels.Frame.core, hj, grade] using h

/-- In the original coefficient norm, the complete nonunit horizon-four
    vector has a scalar leading map. The finite error is paid only once. -/
theorem four_step {G : Gauge} (hG : G.Simple) {C : Family G} {W : Worth}
    (paid : TrueSteps C W) (m N p : ℕ) (hr : C.ref 4 ≤ m) (hm : m < N)
    (x : (C.labels.level 4).Coeff) :
    let F := C.labels.level 4
    let z := fun k => F.core (((C.factory 4 N p).entries k x).x)
    let r := (C.path.levels.budget m).threshold / (C.path.levels.budget (m+1)).threshold
    F.coeffSize (z m - (r^2 : ℂ) • z (m+1)) ≤ barunit (C.S.block m) * F.coeffSize (z (m+1)) ∧
    |F.coeffSize (z m) - r^2 * F.coeffSize (z (m+1))| ≤
      barunit (C.S.block m) * F.coeffSize (z (m+1)) := by
  let F := C.labels.level 4
  let z (k : ℕ) := F.core (((C.factory 4 N p).entries k x).x)
  let r := (C.path.levels.budget m).threshold / (C.path.levels.budget (m+1)).threshold
  obtain ⟨T,diag,_,error⟩ := (paid.reads 4 m N p hr hm).reaches
  have bound := (Work.G08.size_core F _).trans (error x)
  rw [map_sub, four_core hG diag] at bound
  change F.coeffSize (z m - ((r : ℂ)^2) • z (m+1)) ≤ _ at bound
  refine ⟨bound, ?_⟩
  have pos : 0 < r := div_pos (C.path.levels.budget m).threshold_pos
    (C.path.levels.budget (m+1)).threshold_pos
  have size : F.coeffSize (((r : ℂ)^2) • z (m+1)) = r^2 * F.coeffSize (z (m+1)) := by
    rw [Size.smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg pos.le]
  have upper := Work.G08.size_triangle F (z m) (((r : ℂ)^2) • z (m+1))
  have lower := Work.G08.size_triangle F (((r : ℂ)^2) • z (m+1)) (z m)
  rw [size] at upper lower
  rw [Work.G08.size_sub_rev] at lower
  change |F.coeffSize (z m) - r^2 * F.coeffSize (z (m+1))| ≤ _
  exact abs_le.mpr ⟨by linarith only [lower,bound], by linarith only [upper,bound]⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.four_bidegree
#print axioms OctoberRecovery.Sharp.four_core
#print axioms OctoberRecovery.Sharp.four_step
