import ChargeLimit.BornAdjoint
import ChargeLimit.BornResponse

/-! Three physical numbers, built only from compact words at
exactly the indicated length. Auxiliary profiles have no cutoff
dependence. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Born
open Ordered Physical FromTarget
variable {R : QuantumTheory} {f : Test} {α : Fin 2} {n : ℕ}
variable {z y w u v t : ℂ}
open Physical.Moment
variable {A B : Moment.Family} {m : ℕ} {M N : Moment.Functional}

lemma ho_smul (z : ℂ) {A : Moment.Family} (h : A ∈ homogeneous 1) :
    (fun T => z • A T) ∈ homogeneous 1 :=
  (homogeneous 1).smul_mem z h

lemma ho_response (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    rhs 1 α true f ∈ homogeneous 1 := by
  unfold Physical.Moment.rhs Physical.varied
  simp only [if_true,one_smul]
  iterate 3
    apply ho_sum
    intro _ _
  apply ho_smul
  exact ho_field _ hf

lemma ho_drift (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    (fun T => driftField T (mixedWeight α α) (.bilinear true) f) ∈ homogeneous 1 := by
  unfold driftField
  apply ho_sum
  intro μ _
  apply ho_smul
  exact ho_field (.bilinear true) (partial_compact hf μ)

lemma ho_left (z y : ℂ) (α : Fin 2) (i : ℕ) :
    (fun R => leftTest R z y α i) ∈ homogeneous 1 := by
  unfold leftTest QuantumTheory.supercurrent
  iterate 3
    apply ho_sum
    intro _ _
  apply ho_smul
  exact ho_field _ (supported.compact (standard_covered i))

lemma ho_comm {C D : Moment.Family} (h : C ∈ homogeneous 1) (g : D ∈ homogeneous 1) :
    (fun T => δ (C T) (D T) 1) ∈ homogeneous (1 + 1) :=
  (homogeneous (1+1)).sub_mem (ho_mul h g) ((homogeneous (1+1)).smul_mem 1 (ho_mul g h))

lemma ho_cast {i j : ℕ} {C : Moment.Family} (e : i = j) (h : C ∈ homogeneous i) :
    C ∈ homogeneous j := e ▸ h

lemma ho_single (z y : ℂ) (α : Fin 2) (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    (fun T => singleAt T z y α n true f) ∈ homogeneous 2 := by
  have h := ho_left z y α (innerIndex n)
  have g := ho_field (.bilinear true) hf
  unfold singleAt
  exact ho_cast (show 1+1 = 2 from rfl) (ho_comm h g)

def normWord (α : Fin 2) (hf : HasCompactSupport (⇑f)) :=
  pair (ho_response α hf) (rhs 1 α true f)

def derivativeWord (α : Fin 2) (hf : HasCompactSupport (⇑f)) :=
  pair (ho_field (.bilinear true) hf)
    (fun T => driftField T (mixedWeight α α) (.bilinear true) f)

def actionWord (z y : ℂ) (α : Fin 2) (n : ℕ) (hf : HasCompactSupport (⇑f)) :=
  pair (ho_response α hf) (fun T => singleAt T z y α n true f)

lemma norm_length (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    normWord α hf ∈ homogeneous 2 :=
  ho_cast (show 1+1 = 2 from rfl) (pair_mem (ho_response α hf) (ho_response α hf))

lemma derivative_length (α : Fin 2) (hf : HasCompactSupport (⇑f)) :
    derivativeWord α hf ∈ homogeneous 2 :=
  ho_cast (show 1+1 = 2 from rfl) (pair_mem (ho_field (.bilinear true) hf) (ho_drift α hf))

lemma action_length (z y : ℂ) (α : Fin 2) (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    actionWord z y α n hf ∈ homogeneous 3 :=
  ho_cast (show 1+2 = 3 from rfl) (pair_mem (ho_response α hf) (ho_single z y α n hf))

end ChargeLimit.Born
