import LocalBounds.RestoreSlots
/-!
# Eight uncentered words on a compact segment of the inward ray

Index 2 and 3 have no scalar. Each other index acquires exactly one
single-field term when the constant is put back. Both factors remain on
the original smooth domain before external compression.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
local notation "OpH" => H →L[ℂ] H

variable {x : ℕ → ℝ → physicalSite q z w}

theorem Compose.full_blocks (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) (n : ℕ) (i : Fin 8) :
    lowerControl n (siteBlock 0 x x e i) := by
  obtain ⟨A,_,ha⟩ := inward_blocks loc hw hu hx n
  have h (k : Fin 8) : lowerControl n (siteBlock v x x e k) :=
    ⟨A,fun r hr => ha k r hr e he⟩
  have hb (r : ℝ → ℝ) : lowerControl n
      (fun a j => cutAt s e (x j (r a)).b) := by
    refine lower_single g q.positive (F.point (ℓ 3)) he.1 n
      (fun a => coordinates (r a • w)) ?_
    intro a j
    exact congrArg (cutAt s e) (hx j (r a)).2.2.2
  have ha (r : ℝ → ℝ) : lowerControl n
      (fun a j => cutAt s e (x j (r a)).a) := by
    refine lower_single g q.positive (F.point (ℓ 1)) he.1 n
      (fun a => coordinates (r a • w)) ?_
    intro a j
    exact congrArg (cutAt s e) (hx j (r a)).2.1
  have hfield (r : ℝ → ℝ) : lowerControl n
      (fun a j => cutAt s e (x j (r a)).e) := by
    refine lower_single g q.positive (F.point (ℓ 2)) he.1 n
      (fun a => coordinates (r a • w)) ?_
    intro a j
    exact congrArg (cutAt s e) (hx j (r a)).2.2.1
  let C (k : Fin 8) (r : ℝ) (j : ℕ) :=
    correctionSlot (cutAt s e) (x j (r/2)) (x j (-(r/2))) k
  have hz : lowerControl n (fun (_ : ℝ) (_ : ℕ) => (0:OpH)) :=
    ⟨0,fun _ _ => ⟨cauchySeq_const _,fun _ => (norm_zero).le⟩⟩
  have hc : ∀ k, lowerControl n (C k) := check_eight (fun k => lowerControl n (C k))
    (hb (fun r => r/2)) (hb (fun r => -(r/2))) hz hz
    (ha (fun r => r/2)) (ha (fun r => -(r/2)))
    (hfield (fun r => r/2)) (hfield (fun r => -(r/2)))
  exact lower_add (k := siteBlock 0 x x e i) (h i) (hc i) v
    (fun r j => restore_slots (cutAt s e) (x j (r/2)) (x j (-(r/2))) v i)

theorem Compose.full_cauchy (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) (i : Fin 8) (r : ℝ) (hr : 0 < r) :
    CauchySeq (siteBlock 0 x x e i r) := by
  obtain ⟨n,hn⟩ := rayFloor_small hr
  obtain ⟨_,h⟩ := full_blocks loc hw hu hx he n i
  exact (h r hn).1

theorem Compose.full_bound (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) (i : Fin 8)
    (hc : ∀ j, Continuous fun u => siteBlock 0 x x e i (Real.exp (-u)) j) (b : ℝ) :
    ∃ A : ℝ, ∀ u ∈ Icc (0:ℝ) b, ∀ j : ℕ, ‖siteBlock 0 x x e i (Real.exp (-u)) j‖ ≤ A := by
  obtain ⟨n,hn⟩ := rayFloor_small (Real.exp_pos (-b))
  obtain ⟨A,h⟩ := full_blocks loc hw hu hx he n i
  apply prefix_bound (fun j u => siteBlock 0 x x e i (Real.exp (-u)) j) hc n
  refine ⟨A,?_⟩
  intro u hu
  exact (h _ (hn.trans (Real.exp_le_exp.mpr (neg_le_neg hu.2)))).2

#print axioms XuGap.Compose.full_blocks
#print axioms XuGap.Compose.full_cauchy
#print axioms XuGap.Compose.full_bound
end XuGap
