import GoldCompact

/-! # Compact retained representatives of physical columns

For both cutoff laws the absolute source budget follows from the
physical diagonals at subsets of the insertion sites. No bound on a
fermionic inverse or on the full propagated vectors is needed.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

section
variable {N : Side} {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry N b w)
include h

theorem sourceBeam_quotient {O : GaugeField (N*2) → Grassmann N} (ho : Tame O) :
    let z := ∫ u, sourceBeam (N:=N) b w (fun _ => 1) u ∂city _
    z ≠ 0 ∧ (∫ u, sourceBeam b w O u ∂city _) / z = expectation b w O := by
  intro z
  unfold z
  rw [(sourceBeam_read h (tame_const 1)).2]
  refine ⟨(h.finite ho).2,?_⟩
  rw [(sourceBeam_read h ho).2,sea_integral (fun U hu => (h.admissible U hu).1),
    sea_integral (fun U hu => (h.admissible U hu).1),div_div_div_cancel_right₀ mass_ne]
  rfl

theorem sourceBeam_diagonal_norm {j : ℕ} (x : Fin j → Lattice N) (a : ℝ)
    {O : GaugeField (N*2) → Grassmann N} (ho : Tame O)
    {A M : ℝ} (hb : ∀ V : GaugeField (N*2), Regular (fermionLinks V) →
      ‖amplitude (opposite N) (fermionLinks V) (O V)‖ ≤ A *
        diagonalSum x a (fun P => amplitude (opposite N) (fermionLinks V) (P V)))
    (hm : A * diagonalSum x a (expectation b w) ≤ M) :
    (∫ u, ‖sourceBeam b w O u‖ ∂city _) ≤
      M * ‖∫ u, sourceBeam (N:=N) b w (fun _ => 1) u ∂city _‖ := by
  let F := fun P : GaugeField (N*2) → Grassmann N => ∫ s, sourceBeam b w P s ∂city _
  have hv : F (fun _ => 1) ≠ 0 := (sourceBeam_quotient h ho).1
  have he : diagonalSum x a (expectation b w) = diagonalSum x a F / ‖F (fun _ => 1)‖ := by
    rw [diagonalSum,diagonalSum,Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← (sourceBeam_quotient h (diagonalProduct_tame u)).2,norm_div,mul_div_assoc]
  rw [he,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hv)] at hm
  exact (sourceBeam_diagonal h x a ho A hb).trans hm
end

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    {D M : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D) (hM : 0 ≤ M)
    {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1)))) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ) {a : ℝ} (ha : 0 < a)
include hD hM h hx ha

theorem retainedBeam_compact_column
    (hm : ((∏ n, ∑ p, ‖Z (l n) p‖ * pairedFactor a p) * Real.sqrt j.factorial) *
      diagonalSum x a (expectation b w) ≤ M)
    (z : Orbit (cell m B R.L i) → ℂ)
    (hz : z =ᵐ[city _] retainedBeam G m B β i (d+1) b w (fun _ => 1)) :
    let v := ∫ s, z s ∂city _
    v ≠ 0 ∧ ∃ g ∈ retainedTests (cell m B R.L i) D M,
      (∀ᵐ s ∂city _, z s * g (readLinks s) = retainedBeam G m B β i (d+1) b w (column x l Z) s) ∧
      Integrable (fun s => z s * g (readLinks s)) (city _) ∧
      (∫ s, z s * g (readLinks s) ∂city _) / v = expectation b w (column x l Z) := by
  intro v
  have ho := column_tame x l Z
  have hb := sourceBeam_diagonal_norm h x a ho (by
    intro V hV
    rw [mul_assoc]
    exact local_column_bound _ _ hV V ha x hx l Z (diagonalSum_nonneg x a _)
      (diagonalSum_bound x a _ _ V)) hm
  obtain ⟨g,hg,_,he,_⟩ := retainedBeam_compact_test G m B β i d hD hM h ho hb
  have hp : (fun s => z s * g (readLinks s)) =ᵐ[city _] retainedBeam G m B β i (d+1) b w
      (column x l Z) := hz.mono fun s hs => by dsimp only; rw [hs,he]
  have hv := integral_congr_ae hz
  obtain ⟨hn,hy⟩ := retainedBeam_expectation G m B β i (d+1) h ho
  refine ⟨ne_of_eq_of_ne hv hn,g,hg,hp,(retainedBeam_total G m B β i (d+1) h ho).1.congr hp.symm,?_⟩
  unfold v
  rw [integral_congr_ae hp,hv]
  exact hy

end
end Paper.Occupied
