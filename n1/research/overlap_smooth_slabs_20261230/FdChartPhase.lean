import FdChartClaim

/-!
# Keep the internal fermion phases when the physical smear changes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {A : Chart T M P}
variable {n : ℕ} {p : Fin n → P} {f g : Fin n → Test} {h : List L → ℂ}
variable {W : Set (Fin n → E4)} {w b : Word R}

theorem chart_counts (d : ∀ p f g, R.rows (A.letter p f) = R.rows (A.letter p g))
    (p : Fin n → P) (f g : Fin n → Test) :
    count R (chartList A p f) = count R (chartList A p g) ∧
      internal R (chartList A p f) = internal R (chartList A p g) := by
  induction n with
  | zero => simp [chartList]
  | succ n ih =>
    obtain ⟨i,j⟩ := ih (fun k => p k.succ) (fun k => f k.succ) (fun k => g k.succ)
    unfold chartList at *
    rw [List.ofFn_succ,List.ofFn_succ,count,count,internal,internal,d _ _ (g 0),i,j]
    exact ⟨rfl,rfl⟩

theorem scale_pair {Y : Type} [MeasureSpace Y] (c : ℂ) (Z : Y × Y → ℂ) (a b : Y → ℂ) :
    c * reflectedMean Z a b = reflectedMean (fun v => c * Z v) a b := by
  unfold reflectedMean
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  ring

theorem chart_phase : ChartPhaseClaim := by
  intro T L P R M A h d e n p
  obtain ⟨Z,z,k⟩ := e p
  let w := chartList A p 0
  let c := internal R w * OsReflection.phase (count R w + count R w)
  refine ⟨fun v => c * Z v,continuousOn_const.mul z,?_⟩
  intro a b f g u i v j
  have l : R.admitted (chartList A p f) := i ▸ a.property.1
  have m : R.admitted (chartList A p g) := j ▸ b.property.1
  obtain ⟨r,t⟩ := chart_counts d p f 0
  obtain ⟨s,-⟩ := chart_counts d p g 0
  rw [OsReflection.kernel,i,j,r,t,s,k f g u l v m]
  exact scale_pair c Z _ _

#print axioms FieldReconstruction.chart_counts
#print axioms FieldReconstruction.scale_pair
#print axioms FieldReconstruction.chart_phase
end FieldReconstruction
