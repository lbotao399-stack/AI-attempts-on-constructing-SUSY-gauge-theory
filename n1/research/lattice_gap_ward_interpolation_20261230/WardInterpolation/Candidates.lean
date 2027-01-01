import WardInterpolation.Affine
import WardInterpolation.Half

/-!
# A single coefficient of the current on all selections

Vary the current in one affine line of raw representatives. One coefficient
must be common to the two spin components and all input levels. It can
initially be refitted on each pair of small blocks at every tolerance.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered
set_option maxHeartbeats 850000

namespace WardInterpolation.Native

variable {P : Programme} (R' : Renormalization P.tr)

/-- Linearity in the current is separate from linearity in the input.
The current always occupies the first slot. -/
theorem shell_affine (s : Selection P.R) (J K : Fin 4 → Label) (z : ℂ)
    (g F : Test) (l : Word Label) (V : Label) :
    shell R' s (fun μ => J μ + z • K μ) g F l V =
      shell R' s J g F l V + z • shell R' s K g F l V := by
  funext t
  change flux R' s (fun μ => J μ + z • K μ) V g F l t.1 t.2 =
    flux R' s J V g F l t.1 t.2 + z • flux R' s K V g F l t.1 t.2
  simp only [flux, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  let m := slot R' (s.p t.1) (s.c t.2) [] (partialT μ F) ((V, g) :: l)
  change m (J μ + z • K μ) = m (J μ) + z • m (K μ)
  rw [map_add, map_smul]

abbrev Currents := Fin 4 → Fin 2 → Label

/-- The two questions in a test may be unrelated. A question includes
its own spin component, input label, level and finite set of probes. -/
structure Question (G : ℕ → Set Label) where
  α : Fin 2
  k : ℕ
  V : Label
  input : V ∈ G k
  S : Finset (Probe P)
  small : S.card ≤ budget (observations R') (Label.dim (k + 1))

variable {G : ℕ → Set Label}

def response (q : Question R' G) (J : Currents) : Site → ↥q.S → ℂ × ℂ :=
  blockTarget (current R' (fun μ => J μ q.α)) q.V q.S

def design (q : Question R' G) :=
  columns (observations R') (Label.dim (q.k + 1)) q.S

theorem response_affine (q : Question R' G) (J K : Currents) (z : ℂ) :
    response R' q (J + z • K) = response R' q J + z • response R' q K := by
  funext t p
  let u := p.val
  have h := shell_affine R' u.s (fun μ => J μ q.α) (fun μ => K μ q.α) z u.g
  exact Prod.ext (congrFun (h (reference u.g) [] q.V) t) (congrFun (h u.F u.l q.V) t)

/-- Independent output label and vacuum scalars for each question.
Only z is shared. The two questions are allowed to be the same. -/
def TwoBlocks (G : ℕ → Set Label) (J K : Currents) : Prop :=
  ∀ q r : Question R' G, ∀ ε : ℝ, 0 < ε → ∃ z : ℂ,
    closeAt (design R' q) (response R' q J + z • response R' q K) ε ∧
    closeAt (design R' r) (response R' r J + z • response R' r K) ε

/-- Recover a single parameter, followed by the common variations.
The line can describe complete name lists varying with the current.
The statement does not infer the physical normalization of that line. -/
theorem line_ward_iff (G : ℕ → Set Label) (span : ∀ k, Submodule.span ℂ (G k) = Label.dim k)
    (n : ℂ → Names) (J K : Currents) (law : ∀ z, (n z).J = J + z • K) :
    TwoBlocks R' G J K ↔ ∃ z : ℂ, ∃ d : Fin 2 → Module.End ℂ Label,
      WardBesideHalf P R' (install (n z) d) ∧ Shift (install (n z) d) := by
  let s (q : Question R' G) (z : ℂ) :=
    ∀ ε : ℝ, 0 < ε → closeAt (design R' q) (response R' q J + z • response R' q K) ε
  have fit (q : Question R' G) (z : ℂ) :
      s q z ↔ TestOn (observations R') (current R' (fun μ => (n z).J μ q.α))
        (Label.dim (q.k + 1)) q.V q.S := by
    rw [testOn_iff_norm, law z]
    change s q z ↔ ∀ ε : ℝ, 0 < ε → closeAt (design R' q) (response R' q (J + z • K)) ε
    rw [response_affine]
  constructor
  · intro h
    have line : ∀ q x y, x ≠ y → s q x → s q y → ∀ z, s q z :=
      fun q => full_line (design R' q) (response R' q J) (response R' q K)
    have pair : ∀ q r, ∃ z, s q z ∧ s r z := fun q r =>
      freeze_pair (design R' q) (response R' q J) (response R' q K)
        (design R' r) (response R' r J) (response R' r K) (h q r)
    obtain ⟨z, hz⟩ := common_parameter s line pair
    refine ⟨z, (ward_iff R' (n z) G span).mp ?_⟩
    intro α k V hV S hs
    let q : Question R' G := ⟨α, k, V, hV, S, hs⟩
    exact (fit q z).mp (hz q)
  · rintro ⟨z, d, hw, hd⟩ q r ε hε
    have tests := (ward_iff R' (n z) G span).mpr ⟨d, hw, hd⟩
    have good (p : Question R' G) : s p z :=
      (fit p z).mpr (tests p.α p.k p.V p.input p.S p.small)
    exact ⟨z, good q ε hε, good r ε hε⟩

end WardInterpolation.Native
end
