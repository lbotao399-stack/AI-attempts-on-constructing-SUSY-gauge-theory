import SectorGap.FitLattice

/-!
# An equivalent fit for one pair of product labels

The comparison column space has exactly dimF k coordinates, even
if the labels of weight at most k satisfy many field equations.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.RingSplit.FreeModel
open Handoff

variable {P : Programme} {s : Selection P.R} {X : Auxiliary P} {o : Ops}
  {q e : ℕ → ℕ} {ω ν : Word (P.limit s).T.L → ℂ}

theorem one_pair {k : ℕ} (T : Table k) (t : Calibrated X s T)
    (onto : Function.Surjective (P.limit s).read)
    (dim : (P.limit s).T.dim k = (Label.dim k).map (P.limit s).read)
    (H : Chart X s o) (lin : LinearFront X.d (target s ω ν))
    (lim : Limits X.d (lattice X s q e) (target s ω ν))
    {r : ℕ → ℝ} (hp : ∀ j, 0 < r j) (hr : Tendsto r atTop (𝓝 0))
    (power : ℕ → ℝ) (p : Profiles) (v w : Label) :
    Rows X.d (lattice X s q e) r power p v w (columns T) ↔
      ∃ D : ℕ → (P.limit s).T.L, (∀ j, D j ∈ (P.limit s).T.dim k) ∧
        Branch X.d ω ν r power p ((P.limit s).read v) ((P.limit s).read w) D := by
  have sur : Function.Surjective (mapWord (P.limit s).read) :=
    lift_word (s := s) onto
  have compare (c : ℕ → Coeff (dimF k)) (D : ℕ → (P.limit s).T.L)
      (hc : ∀ j, (P.limit s).read (∑ i, c j i • columns T i) = D j) :
      Estimate X.d (target s ω ν) r power p v w (columns T) c ↔
        Full X.d (laws ω ν) r power p ((P.limit s).read v) ((P.limit s).read w) D :=
    fit_value (ρ := (P.limit s).read) (G := laws ω ν) sur lin hc X.d_pos hr hp
  rw [rows_iff lim X.d_pos hr hp]
  constructor
  · rintro ⟨c,fit⟩
    let D := fun j => (P.limit s).read (∑ i, c j i • columns T i)
    refine ⟨D,fun j => ?_,((compare c D (fun _ => rfl)).mp fit).branch⟩
    rw [dim]
    exact ⟨_,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (T.x i).2),rfl⟩
  · rintro ⟨D,hD,h⟩
    have inc (j) : D j ∈ (Label.dim k).map (P.limit s).read := by
      rw [← dim]
      exact hD j
    choose c hc using fun j => H.coordinates T t (D j) (inc j)
    simp only [column_sum] at hc
    refine ⟨c,(compare c D hc).mpr (h.full ?_)⟩
    exact fun χ j z => exists_scaled (hp j) z χ

theorem pure_representative (par : OneMap.ParityOfLabels P) {n : ℕ}
    (dim : (P.limit s).T.dim n = (Label.dim n).map (P.limit s).read)
    {V : (P.limit s).T.L} (hV : V ∈ (P.limit s).T.dim n)
    (pV : (P.limit s).T.par V = V ∨ (P.limit s).T.par V = -V) :
    ∃ v ∈ Label.dim n, (P.limit s).read v = V ∧
      (Symmetry.lpar v = v ∨ Symmetry.lpar v = -v) := by
  rw [dim] at hV
  obtain ⟨u,hu,rfl⟩ := hV
  refine parity_lift Symmetry.lpar Symmetry.lpar_lpar (P.limit s).read
    (fun _ hv => Symmetry.lpar_dim hv) u hu ?_
  rw [par s u]
  exact pV

theorem pure_read (par : OneMap.ParityOfLabels P) (s : Selection P.R)
    {v : Label} (hv : Symmetry.lpar v = v ∨ Symmetry.lpar v = -v) :
    (P.limit s).T.par ((P.limit s).read v) = (P.limit s).read v ∨
    (P.limit s).T.par ((P.limit s).read v) = -(P.limit s).read v := by
  rw [← par s v]
  exact hv.imp (fun h => by rw [h]) (fun h => by rw [h,map_neg])

#print axioms SectorGap.Fit.one_pair
#print axioms SectorGap.Fit.pure_representative
#print axioms SectorGap.Fit.pure_read
end SectorGap.Fit
