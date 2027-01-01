import TotalJets.Relations

/-! # The necessary and sufficient consistency condition -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ}

/-! Consistency on curls is exact even in the presence of nonempty test derivatives. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}


theorem divS_good (hT : IsRen tr T) (hU : U ∈ vec n) :
    OneMap.Good tr (n + 2) (divS T U) := by
  rw [divS_apply]
  exact good_sum _ _ fun μ _ => S_good μ (hT n _ (mem_vec.mp hU μ))

theorem Stage.old (h : Stage tr (n + 1) T) (hm : m < n) (hU : U ∈ vec m) :
    T (divD U) = divS T U := by
  rw [divD_apply, divS_apply, map_sum]
  exact Finset.sum_congr rfl fun μ _ => h.rule m (by omega) _ (mem_vec.mp hU μ) μ

theorem Stage.curl (h : Stage tr (n + 1) T) (hm : m + 2 ≤ n) (hV : V ∈ Label.dim m)
    (μ ν : Fin 4) : divS T (curl μ ν V) = 0 := by
  rw [TotalJets.curl, map_sub, divS_single, divS_single,
      h.rule m (by omega) V hV ν, h.rule m (by omega) V hV μ]
  exact sub_eq_zero.mpr (S_comm μ ν _)

theorem Stage.descend (h : Stage tr (n + 1) T) (hU : U ∈ generated n) :
    T (divD U) = divS T U := by
  induction hU using Submodule.span_induction with
  | mem W hw =>
    rcases hw with ⟨m,hm,hW⟩ | ⟨m,hm,V,hV,μ,ν,rfl⟩
    · exact h.old hm hW
    rw [divD_curl, map_zero, h.curl hm hV μ ν]
  | zero => rw [map_zero, map_zero, map_zero]
  | add W Z _ _ hW hZ => rw [map_add, map_add, map_add, hW, hZ]
  | smul c W _ hW => rw [map_smul, map_smul, map_smul, hW]

/-! Factor a compatible column assignment through its image and extend to all labels. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}


theorem factor {X : Type} [AddCommGroup X] [Module ℂ X] (d : X →ₗ[ℂ] Label)
    (s : X →ₗ[ℂ] Fam) (h : ∀ x, d x = 0 → s x = 0) :
    ∃ A : Label →ₗ[ℂ] Fam, ∀ x, A (d x) = s x := by
  obtain ⟨u, hu⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨A, hA⟩ := LinearMap.exists_extend (p := LinearMap.range d) (s ∘ₗ u)
  refine ⟨A, fun x => ?_⟩
  have E : A (d x) = s (u (d.rangeRestrict x)) := LinearMap.ext_iff.mp hA (d.rangeRestrict x)
  rw [E, ← sub_eq_zero, ← map_sub]
  apply h
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hu (d.rangeRestrict x))

/-! One source for both the old columns and all new derivatives. -/

variable {m k : ℕ} {T A : Label →ₗ[ℂ] Fam}
variable {U : Current}


def bundle (n : ℕ) : Submodule ℂ (Label × Current) :=
  (Label.dim (n + 1)).prod (vec n)

def assemble : Label × Current →ₗ[ℂ] Label :=
  (LinearMap.fst ℂ Label Current) + divD ∘ₗ (LinearMap.snd ℂ Label Current)

def readout (T : Label →ₗ[ℂ] Fam) : Label × Current →ₗ[ℂ] Fam :=
  (T ∘ₗ LinearMap.fst ℂ Label Current) + (divS T ∘ₗ LinearMap.snd ℂ Label Current)

def cover (n : ℕ) : Submodule ℂ Label := (bundle n).map assemble

theorem in_cover : W ∈ cover n ↔ ∃ V ∈ Label.dim (n + 1),
    ∃ U ∈ vec n, V + divD U = W := by
  constructor
  · rintro ⟨⟨V,U⟩,⟨hV,hU⟩,hW⟩
    exact ⟨V,hV,U,hU,hW⟩
  rintro ⟨V,hV,U,hU,hW⟩
  exact ⟨(V,U),⟨hV,hU⟩,hW⟩

theorem old_covered (n : ℕ) : Label.dim (n + 1) ≤ cover n :=
  fun V hV => in_cover.mpr ⟨V,hV,0,zero_mem _,by rw [map_zero, add_zero]⟩

theorem cover_le (n : ℕ) : cover n ≤ Label.dim (n + 2) := by
  intro W hW
  obtain ⟨V,hV,U,hU,rfl⟩ := in_cover.mp hW
  exact add_mem (OneMap.dim_mono (by omega) hV) (divD_level hU)

def Prescribes (n : ℕ) (T A : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ V ∈ Label.dim (n + 1), ∀ U ∈ vec n, A (V + divD U) = T V + divS T U

/-- Exact obstruction for a given stage, including any extra relations. -/
def Consistent (n : ℕ) (T : Label →ₗ[ℂ] Fam) : Prop :=
  ∀ U ∈ relations n, T (divD U) = divS T U

theorem consistent_iff :
    Consistent n T ↔ ∃ A : Label →ₗ[ℂ] Fam, Prescribes n T A := by
  constructor
  · intro h
    let p := (bundle n).subtype
    obtain ⟨A,hA⟩ := factor (assemble ∘ₗ p) (readout T ∘ₗ p) (by
      rintro ⟨⟨V,U⟩,⟨hV,hU⟩⟩ e
      change V + divD U = 0 at e
      have hd : divD U = -V := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
      change T V + divS T U = 0
      have hs := h U ⟨hU, show divD U ∈ Label.dim (n + 1) by rw [hd]; exact neg_mem hV⟩
      rw [← hs, ← map_add, e, map_zero])
    exact ⟨A,fun V hV U hU => hA ⟨(V,U),⟨hV,hU⟩⟩⟩
  rintro ⟨A,h⟩ U ⟨hU,hd⟩
  have a := h (divD U) hd 0 (zero_mem _)
  have b := h 0 (zero_mem _) U hU
  rw [map_zero, add_zero, map_zero, add_zero] at a
  rw [zero_add, map_zero, zero_add] at b
  exact a.symm.trans b

theorem Syzygies.consistent (s : Syzygies) (h : Stage tr (n + 1) T) :
    Consistent n T :=
  fun _ hU => h.descend (s n hU)

#print axioms TotalJets.divS_good
#print axioms TotalJets.Stage.old
#print axioms TotalJets.Stage.curl
#print axioms TotalJets.Stage.descend
#print axioms TotalJets.factor
#print axioms TotalJets.bundle
#print axioms TotalJets.assemble
#print axioms TotalJets.readout
#print axioms TotalJets.cover
#print axioms TotalJets.in_cover
#print axioms TotalJets.old_covered
#print axioms TotalJets.cover_le
#print axioms TotalJets.Prescribes
#print axioms TotalJets.Consistent
#print axioms TotalJets.consistent_iff
#print axioms TotalJets.Syzygies.consistent

end TotalJets
end
