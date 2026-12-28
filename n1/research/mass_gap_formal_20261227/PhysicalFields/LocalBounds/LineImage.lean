import LocalBounds.RigidCore
import LocalBounds.OddRotation

/-!
Point form covariance on the common domain produces identities for
the actual translated line smears there. The unitary V on the smears
may include a spatial or temporal translation in addition to U.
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

variable {O O' : Set Spacetime} {p p' : Bool} {A B : Ops D}

variable {U V : H ≃ₗᵢ[ℂ] H} {k : ℕ} {l : Fin k → Λ} {c : Fin k → ℂ} {a : Λ}


def Compose.coreIntertwines (h : preservesBands s V) (A B : Ops D) :=
  ∀ u : D, coreIso h (A.act u) = B.act (coreIso h u)

theorem Compose.intertwines_inner (h : preservesBands s V)
    (eq : ∀ u v : D, ⟪u,A.act v⟫_ℂ = ⟪coreIso h u,B.act (coreIso h v)⟫_ℂ) :
    coreIntertwines h A B := by
  intro v
  apply ext_inner_left ℂ
  intro x
  obtain ⟨u,rfl⟩ := (coreIso h).surjective x
  rw [LinearIsometryEquiv.inner_map_map,eq]

theorem Compose.intertwines_dagger (h : preservesBands s V) (e : coreIntertwines h A B) :
    coreIntertwines h A.dagger B.dagger := by
  refine intertwines_inner h fun u v => ?_
  rw [← A.pair,← B.pair,← e _,LinearIsometryEquiv.inner_map_map]

theorem Compose.turns_regular (h : preservesBands s U) (t : turnsPoint F U a l c) (u v : D) :
    (F.point a).regular.form u v =
      ∑ i, c i * (F.point (l i)).regular.form (coreIso h u) (coreIso h v) := by
  refine tendsto_nhds_unique ((F.point a).partial_limit u v)
    ((tendsto_finset_sum Finset.univ fun i _ =>
      ((F.point (l i)).partial_limit (coreIso h u) (coreIso h v)).const_mul (c i)).congr'
      (Eventually.of_forall fun j => ?_))
  exact (t _ _ _ _ (congrArg Subtype.val (trunc_iso h j u))
    (congrArg Subtype.val (trunc_iso h j v))).symm

omit [CompleteSpace H] in
theorem Compose.sum_ops_pairing {ι : Type*} [Fintype ι] (c : ι → ℂ) (A : ι → Ops D) (u v : D) :
    ⟪u,(∑ i, c i • A i).act v⟫_ℂ = ∑ i, c i * ⟪u,(A i).act v⟫_ℂ := by
  let f : Ops D →ₗ[ℂ] ℂ :=
    { toFun := fun B => ⟪u,B.act v⟫_ℂ
      map_add' := fun B C => inner_add_right _ (B.act v) (C.act v)
      map_smul' := fun z B => inner_smul_right u (B.act v) z }
  change f (∑ i, c i • A i) = ∑ i, c i * f (A i)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

theorem Compose.line_image (h : preservesBands s U) (h' : preservesBands s V)
    (turn : turnsPoint F U a l c) (x y : Spacetime) (f : TimeTest)
    (motion : ∀ t : ℝ, ∀ u : D, coreIso h (m.move (x+t • basis 0) u) =
      m.move (y+t • basis 0) (coreIso h' u)) :
    coreIntertwines h' (lineOperator g pos (F.point a) f x)
      (∑ i, c i • lineOperator g pos (F.point (l i)) f y) := by
  refine intertwines_inner h' fun u v => ?_
  rw [sum_ops_pairing]
  let A (i : Fin k) (t : ℝ) := f t * (F.point (l i)).regular.form
    (m.move (y+t • basis 0) (coreIso h' u)) (m.move (y+t • basis 0) (coreIso h' v))
  have hi (i : Fin k) : Integrable (A i) :=
    (Chart.line y).weak_integrable m (F.point (l i)) f _ _
  change ⟪u,(Chart.line x).smear g pos (F.point a) f v⟫_ℂ =
    ∑ i, c i * ⟪coreIso h' u,(Chart.line y).smear g pos (F.point (l i)) f (coreIso h' v)⟫_ℂ
  simp_rw [Chart.weak]
  change _ = ∑ i, c i * ∫ t, A i t
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => (hi i).const_mul (c i))]
  apply integral_congr_ae
  filter_upwards with t
  rw [turns_regular h turn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Chart.line,motion,A,mul_left_comm (f t) (c i)]

#print axioms XuGap.Compose.intertwines_inner
#print axioms XuGap.Compose.intertwines_dagger
#print axioms XuGap.Compose.turns_regular
#print axioms XuGap.Compose.sum_ops_pairing
#print axioms XuGap.Compose.line_image
end XuGap
