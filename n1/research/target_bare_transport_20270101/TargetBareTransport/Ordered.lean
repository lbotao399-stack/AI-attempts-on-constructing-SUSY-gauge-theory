import TargetBareTransport.SlotLinear
import TargetBareTransport.FaceTurn
import TargetBareTransport.OneSlot

/-! Only 26 choices of the marked direction are needed after taking the alternating reference. The surrounding words are unrestricted fixed mixed words. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

open TargetLabelMotion

def probes (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∀ (m : ℕ) (l : Index) (u v : Word Input) (f : Test),
    let a := unit l
    let t := (a,-ref (faces a))
    Separate (p m) (u ++ (t,f) :: v) →
    Tendsto (fun n => physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ (t,f) :: v)) atTop (𝓝 0)

theorem probe_sum (h : IsBare X mix ι) (ref : (Field → ℂ) →ₗ[ℂ] Bare) (a) :
    X.b a - ι (ref (faces a)) =
      ∑ l : Index, reduce a l • (X.b (unit l) - ι (ref (faces (unit l)))) := by
  have b : X.b a = X.b (expand (reduce a)) := by
    rw [← same_target h a,face_expand,same_target h]
  rw [b,face_expand a]
  simp only [expand,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]

theorem physical_row (h : IsBare X mix ι) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    {m : ℕ} (n : ℕ) {u v : Word Input} {f : Test} {x : Input}
    (sep : Separate (p m) (u ++ (x,f) :: v)) :
    ∃ L : X.R →ₗ[ℂ] ℂ, ∀ r,
      physical (p m) (β m n) c (N m n) (Z m n) (mix m n) (u ++ (r,f) :: v) =
        L (evaluate X ι r) := by
  have a := (separate (evaluate X ι)).mpr sep
  rw [append] at a
  simp only [words,List.map_cons] at a
  obtain ⟨L,e⟩ := row_linear hc β n a
  refine ⟨L,fun r => ?_⟩
  rw [← physical_eq h c β m n,append]
  exact e _

end
end TargetBareTransport

#print axioms TargetBareTransport.probes
#print axioms TargetBareTransport.probe_sum
#print axioms TargetBareTransport.physical_row
