import B7ActualOldLocalMagneticReadHaar432

/-! Literal original LatticeGap/Xi/Ensemble.lean blob23cdca9b magnetic
cover definitions, reentered without its unrelated continuum dependencies.
Only the finite contractible local raw Haar read is proved. -/
noncomputable section
namespace B7ActualOldLocalMagneticRead
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory
open scoped Matrix

def omega0 : SU2 := ⟨⟨colorBasis 0, by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose]⟩, by
  change Matrix.det (colorBasis 0) = 1
  simp [colorBasis, Matrix.det_fin_two]⟩

def omega1 : SU2 := ⟨⟨colorBasis 1, by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose]⟩, by
  change Matrix.det (colorBasis 1) = 1
  simp [colorBasis, Matrix.det_fin_two]⟩

def omega : Fin 4 → SU2 := ![omega0, omega1, 1, 1]

theorem omega_flux : fundamental (omega 0) * fundamental (omega 1) =
    -(fundamental (omega 1) * fundamental (omega 0)) := by
  change colorBasis 0 * colorBasis 1 = -(colorBasis 1 * colorBasis 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two]

variable {n:ℕ}[NeZero n]

def reduce {k : ℕ} (m : ℕ) [NeZero m] (i : Fin k) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

def fold (y : Site (2 * n)) : Site n :=
  (reduce n y.1, reduce n y.2.1, reduce n y.2.2.1, reduce n y.2.2.2)

def twist (y : Site (2 * n)) : SU2 :=
  (if n ≤ y.2.1.val then omega1 else 1) * (if n ≤ y.1.val then omega0 else 1)

def lift (U : Config n) : Config (2 * n) :=
  fun l => twist l.1 * U (fold l.1, l.2) * (twist l.1)⁻¹

def foldLink (e:Link (2*n)):Link n:=(fold e.1,e.2)

variable {I:Type*}[Fintype I]

def liftedReadIndex (e:I→Link (2*n))(h:Function.Injective (foldLink ∘ e)):I↪Link n :=
  ⟨foldLink ∘ e,h⟩

theorem actual_magnetic_cover_local_measure (e:I→Link (2*n))
    (h:Function.Injective (foldLink ∘ e)):
    MeasurePreserving (fun U:Config n=>fun i=>lift U (e i)) (linkMeasure n)
      (Measure.pi (fun _ : I=>gaugeHaar)) :=
  local_magnetic_read_measure (liftedReadIndex e h) (fun i=>twist (e i).1)

theorem actual_AP_cover_local_measure (e:I→Link (2*n))
    (h:Function.Injective (foldLink ∘ e)):
    MeasurePreserving (fun U:Config n=>fun i=>U (foldLink (e i))) (linkMeasure n)
      (Measure.pi (fun _ : I=>gaugeHaar)) :=
  local_read_measure (liftedReadIndex e h)

theorem actual_ABP_cover_local_same_integral (e:I→Link (2*n))
    (h:Function.Injective (foldLink ∘ e))(F:(I→SU2)→ℂ)
    (hF:AEStronglyMeasurable F (Measure.pi (fun _ : I=>gaugeHaar))):
    (∫U,F (fun i=>U (foldLink (e i))) ∂linkMeasure n)=
      (∫U,F (fun i=>lift U (e i)) ∂linkMeasure n) :=
  same_local_integral (liftedReadIndex e h) (fun i=>twist (e i).1) F hF

end B7ActualOldLocalMagneticRead
