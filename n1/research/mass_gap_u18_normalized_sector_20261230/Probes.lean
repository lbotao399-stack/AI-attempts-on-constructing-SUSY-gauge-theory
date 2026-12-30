import PhysicalSector.ProbeBasis
import PhysicalSector.Matrices
import PhysicalSector.Diagonal

/-! The two- and four-field limits used in the variance argument of
Schedule sectors §6. One common transformation of the columns, but a
different probe may be used to detect each non-null direction. -/
noncomputable section
open Filter GoT LatticeGap LatticeDag.FieldNodes Module
open scoped Topology ComplexConjugate
namespace PhysicalSector

variable {Y : Type} {o : Ops}
    {allowed : Y → Prop} {two : Y → (Fin 2 → Label) → ℂ} {four : Y → (Fin 2 → Label) → ℝ}

/-- First the short-distance limit q at fixed offset t. Only the
reflected second moment has to be followed as the offset increases. -/
def Probes (o : Ops) (allowed : Y → Prop)
    (two : Y → (Fin 2 → Label) → ℂ) (four : Y → (Fin 2 → Label) → ℝ) : Prop :=
  ∀ n, ∃ (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n)
    (J : Type) (L : J → Label.dim n →ₗ[ℂ] ℂ),
    (∀ V, (∀ i, L i V = 0) → V.1 ∈ freeNull) ∧
    ∀ i, ∃ (W : ℕ → ℕ → Label) (x : ℕ → ℕ → Y),
      (∀ t q, allowed (x t q)) ∧ ∀ V,
      let B := fun t q => ![W t q, o.der 0 (T q V)]
      (∀ t, Tendsto (fun q => two (x t q) (B t q)) atTop (𝓝 (L i V))) ∧
      ∃ b : ℕ → ℝ, (∀ t, Tendsto (fun q => four (x t q) (B t q)) atTop (𝓝 (b t))) ∧
        Tendsto b atTop (𝓝 (‖L i V‖^2))

def RankTest (o : Ops) (allowed : Y → Prop)
    (two : Y → (Fin 2 → Label) → ℂ) (four : Y → (Fin 2 → Label) → ℝ) : Prop :=
  ∀ n, ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
    finrank ℂ (Label.dim n) ≤ d + finrank ℂ ↥(freeNull ⊓ Label.dim n) ∧ A.det ≠ 0 ∧
    ∀ ε > (0 : ℝ), ∃ (V : Fin d → Label.dim n) (W : Fin d → Label) (x : Fin d → Y),
      (∀ i, allowed (x i)) ∧
      ∀ i j, let B := ![W i, o.der 0 (V j)]
             four (x i) B + ‖A i j‖^2 - 2 * (two (x i) B * conj (A i j)).re < ε

theorem test_of_probes (h : Probes o allowed two four) :
    RankTest o allowed two four := by
  intro n
  haveI := labelDim_finite n
  obtain ⟨T, J, L, sep, readings⟩ := h n
  obtain ⟨d, row, col, size, dual⟩ :=
    probe_basis (freeNull.comap (Label.dim n).subtype) L sep
  rw [finrank_comap_subtype] at size
  choose W x ok bounds using fun i => readings (row i)
  let A := (1 : Matrix (Fin d) (Fin d) ℂ)
  refine ⟨d, A, size.le, by simp [A], ?_⟩
  intro ε he
  let B (i j : Fin d) (t q) := ![W i t q, o.der 0 (T q (col j))]
  have a (i j : Fin d) : ∀ᶠ t in atTop, ∀ᶠ q in atTop,
      four (x i t q) (B i j t q) + ‖A i j‖^2 -
        2 * (two (x i t q) (B i j t q) * conj (A i j)).re < ε := by
    obtain ⟨lim, b, sq, outer⟩ := bounds i (col j)
    rw [dual i j] at lim outer
    exact clustered lim sq outer he
  obtain ⟨t, ht⟩ := (eventually_all.mpr fun i => eventually_all.mpr (a i)).exists
  obtain ⟨q, hq⟩ := (eventually_all.mpr fun i => eventually_all.mpr (ht i)).exists
  exact ⟨fun j => T q (col j), fun i => W i t q, fun i => x i t q, fun i => ok i t q, hq⟩

theorem point_probes {P : Points}
    (h : Probes o (fun x : Fin 2 → E4 =>
      (∀ j k, j < k → x j 0 < x k 0) ∧ ∀ j, 0 < x j 0) (fun x B => P 2 x B)
      (fun x B => (P 4 (reflected Zero.refl x) (reflected o.star B)).re)) :
    MixedRank P o :=
  test_of_probes h

def SmearedRank (S : Schwinger) (o : Ops) : Prop :=
  RankTest o (Later (k := 2)) (fun f V => S 2 V f)
    (fun f V => (S 4 (reflected o.star V) (reflected adjoint f)).re)

theorem smeared_probes {S : Schwinger}
    (h : Probes o (Later (k := 2)) (fun f V => S 2 V f)
      (fun f V => (S 4 (reflected o.star V) (reflected adjoint f)).re)) :
    SmearedRank S o :=
  test_of_probes h

#print axioms PhysicalSector.Probes
#print axioms PhysicalSector.RankTest
#print axioms PhysicalSector.test_of_probes
#print axioms PhysicalSector.point_probes
#print axioms PhysicalSector.SmearedRank
#print axioms PhysicalSector.smeared_probes
end PhysicalSector
