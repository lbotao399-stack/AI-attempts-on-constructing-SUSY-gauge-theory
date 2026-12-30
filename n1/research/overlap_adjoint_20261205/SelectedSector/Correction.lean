import SelectedSector.PowerError

/-! Fix the tests and the linear projection before considering any
radial function. The projection fixes every exact coefficient vector.
The error estimate concerns only the defect, even for coefficients
that diverge along the radial limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
variable {I : Type} {x : ℝ → D}

theorem PowerError.map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : PowerError x) (l : D →ₗ[ℂ] E) : PowerError (fun t => l (x t)) :=
  h.control (norm_nonneg l.toContinuousLinearMap) (fun t => l.toContinuousLinearMap.le_opNorm (x t))

structure Correction (rows : I → D →ₗ[ℂ] ℂ) where
  m : ℕ
  select : Fin m → I
  projection : D →ₗ[ℂ] D
  price : ℝ
  nonneg : 0 ≤ price
  kernel : ∀ z i, rows i (projection z) = 0
  fixed : ∀ z, (∀ i, rows i z = 0) → projection z = z
  bound : ∀ z, ‖z - projection z‖ ≤ price * ‖fun j => rows (select j) z‖

variable (rows : I → D →ₗ[ℂ] ℂ)

theorem correction_exists : Nonempty (Correction rows) := by
  obtain ⟨m,sel,hs⟩ := nativeFiniteConstraints rows
  let L := LinearMap.pi (fun j => rows (sel j))
  obtain ⟨p,c,hc,hp,hf,hb⟩ := nativeConstraintProjection L
  refine ⟨m,sel,p,c,hc,fun z => (hs (p z)).mp (fun j => congrFun (hp z) j),
    fun z hz => hf z ?_,hb⟩
  exact funext ((hs z).mpr hz)

variable {rows}

omit [FiniteDimensional ℂ D] in
theorem Correction.decay (a : Correction rows)
    (h : ∀ j, PowerError (fun t => rows (a.select j) (x t))) :
    PowerError (fun t => a.projection (x t) - x t) :=
  (PowerError.coord (z:=fun t j => rows (a.select j) (x t)) h).control a.nonneg
    fun t => by rw [norm_sub_rev]; exact a.bound (x t)

theorem Correction.continuous (a : Correction rows) (h : Continuous x) :
    Continuous (fun t => a.projection (x t)) :=
  a.projection.continuous_of_finiteDimensional.comp h

omit [FiniteDimensional ℂ D] in
theorem Correction.idem (a : Correction rows) (z : D) :
    a.projection (a.projection z) = a.projection z := a.fixed _ (a.kernel z)

#print axioms XuGap.SelectedSector.PowerError.map
#print axioms XuGap.SelectedSector.Correction
#print axioms XuGap.SelectedSector.correction_exists
#print axioms XuGap.SelectedSector.Correction.decay
#print axioms XuGap.SelectedSector.Correction.continuous
#print axioms XuGap.SelectedSector.Correction.idem
end XuGap.SelectedSector
