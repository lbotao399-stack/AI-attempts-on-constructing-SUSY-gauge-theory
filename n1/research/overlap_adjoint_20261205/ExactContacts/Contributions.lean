import ExactContacts.Distinct
import ExactContacts.MarkSmear
import ExactContacts.Magnetic

/-! # Nonnegative marked contributions in the magnetic ensemble -/

noncomputable section
open scoped ComplexOrder
open LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (N : ℕ) (f g : GoT.Test)

structure Profiles (d : ℝ) (f g : GoT.Test) : Prop where
  sep : SepP d [f,g]
  left : ∀ t, 0 ≤ f t
  right : ∀ t, 0 ≤ g t

theorem original_profiles : Profiles X.d X.f X.g :=
  ⟨X.sep,fun t => Complex.nonneg_iff.mpr ⟨(X.f_nonneg t).1,(X.f_nonneg t).2.symm⟩,
    fun t => Complex.nonneg_iff.mpr ⟨(X.g_nonneg t).1,(X.g_nonneg t).2.symm⟩⟩

def contribution (D : Op (X.size N)) (y z : Site (2*X.size N)) (c e : Fin 3) : ℂ :=
  f (X.pos N y) * g (X.pos N z) * gaussian (charge * D)
    (mark (Magnetic.fold y,c) * mark (Magnetic.fold z,e))

def hits (D : Op (X.size N)) : Prop :=
  ∃ y z : Site (2*X.size N), ∃ c e : Fin 3, f (X.pos N y) ≠ 0 ∧ g (X.pos N z) ≠ 0 ∧
    Active D (Magnetic.fold y,c) (Magnetic.fold z,e)

theorem expand (D : Op (X.size N)) :
    gaussian (charge * D) (weighted X N f * weighted X N g) =
      ∑ y, ∑ z, ∑ c, ∑ e, contribution X N f g D y z c e := by
  unfold weighted
  rw [Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm,Finset.sum_mul_sum,map_sum,map_smul,smul_eq_mul,contribution]
  simp only [Finset.mul_sum]

variable {X N f g} {β : ℝ} {U : Config (X.size N)}
  (t : Profiles X.d f g) (h : Magnetic.gaugeDensity β U ≠ 0)
  (y z : Site (2*X.size N)) (c e : Fin 3)

include h t in
theorem nonnegative :
    0 ≤ contribution X N f g (Magnetic.overlap U) y z c e := by
  unfold contribution
  by_cases a : f (X.pos N y) = 0
  · simp [a]
  by_cases b : g (X.pos N z) = 0
  · simp [b]
  have s := supports X t.sep a b
  exact mul_nonneg (mul_nonneg (t.left _) (t.right _)) (magnetic_nonneg (X.lattice N) h
    (fun v => s (congrArg Prod.fst v)))

include h t in
theorem contributing :
    contribution X N f g (Magnetic.overlap U) y z c e ≠ 0 ↔
      f (X.pos N y) ≠ 0 ∧ g (X.pos N z) ≠ 0 ∧
        Active (Magnetic.overlap U) (Magnetic.fold y,c) (Magnetic.fold z,e) := by
  rw [contribution,mul_ne_zero_iff,mul_ne_zero_iff,and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  exact four_iff (magnetic_gw h) (fun v => supports X t.sep a b (congrArg Prod.fst v))

theorem exists_term {I : Type} [Fintype I] {F : I → ℂ} (p : ∀ i, 0 ≤ F i) :
    (∑ i, F i) ≠ 0 ↔ ∃ i, F i ≠ 0 := by
  rw [Ne,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p i)]
  simp

include h t in
theorem weighted_nonneg :
    0 ≤ gaussian (charge * Magnetic.overlap U) (weighted X N f * weighted X N g) := by
  rw [expand]
  exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun e _ => nonnegative t h y z c e

include h t in
theorem weighted_iff :
    gaussian (charge * Magnetic.overlap U) (weighted X N f * weighted X N g) ≠ 0 ↔
      hits X N f g (Magnetic.overlap U) := by
  rw [expand]
  have a := nonnegative t h
  have b := fun y z c => Finset.sum_nonneg (s := Finset.univ) fun e _ => a y z c e
  have v := fun y z => Finset.sum_nonneg (s := Finset.univ) fun c _ => b y z c
  have w := fun y => Finset.sum_nonneg (s := Finset.univ) fun z _ => v y z
  simp only [exists_term w,exists_term (v _),exists_term (b _ _),exists_term (a _ _ _),
    contributing t h,hits]

end ExactContacts.Marked
