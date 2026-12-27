import XuGap.ConeTensor

/-!
# At any fixed positive energy the last low transfer goes to zero
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}
    {P B : ℝ → H →L[ℂ] H} {o : D} {r : EnergyCut (G.P 0) B}
    {X : V →ₗ[ℂ] ℝ → H →L[ℂ] H} {E : ℝ}
    {T : ShellTranslations P (o : H)} {A : CompressedSpinor H} {c : ℂ}

def vanishingReads (T : ShellTranslations P (o : H)) (X : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (E : ℝ) : Submodule ℂ V where
  carrier := {v | Tendsto (fun n => T.read centerTest.test (X v) E (shrinkingTransfer 1 n))
    atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    simp only [Set.mem_setOf_eq] at *
    simpa using hv.add hw
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_setOf_eq] at *
    simpa using hv.const_smul c

theorem HookOrbit.vanishing (h : HookOrbit F.rightHook T X A (G.bandQ r) c)
    (he : 0 < E) (hu : E ≤ 1) (v : V) (i j : Fin 2) :
    F.deriv i j v ∈ vanishingReads T X E := by
  let g := (centerTest.symbol (spinUnit i) (spinUnit j)).test
  have a : F.rightHook.p i (spinUnit j) v = F.deriv i j v := by
    change spinColumn (F.rightHook.d i) (spinUnit j) v = _
    rw [spinColumn_unit]
    rfl
  rw [← a]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have l : Tendsto (fun n => shrinkingTransfer 1 n * E *
      (shellCost g * ‖X v E‖)) atTop (𝓝 0) := by
    simpa using ((shrinkingTransfer_limit 1).mul_const E).mul_const (shellCost g * ‖X v E‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) l
  have hs := shrinkingTransfer_pos zero_lt_one n
  rw [h.derivative_test centerTest he hu hs]
  change ‖((↑(shrinkingTransfer 1 n * E) : ℂ) * Complex.I) •
    T.read g (X v) E (shrinkingTransfer 1 n)‖ ≤ _
  refine (norm_smul_le ((↑(shrinkingTransfer 1 n * E) : ℂ) * Complex.I)
    (T.read g (X v) E (shrinkingTransfer 1 n))).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (mul_pos hs he).le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hs he).le
  refine shellRead_norm g (shrinkingTransfer 1 n * E)
    (A := fun x => T.shift E x (X v E)) (M := ‖X v E‖) ?_
  intro x
  simpa only [one_mul] using (T.shift E x).le_of_opNorm_le (T.norm E x) (X v E)

theorem PointMultiplet.tensor_submodule {Z : Submodule ℂ V}
    (a : ∀ v i j, F.deriv i j v ∈ Z)
    (U : SpinStress V) (κ : ℝ) (l : ℂ) (i j k : Fin 4) :
    cartesian (F.tensor U κ l) i j k ∈ Z := by
  have d (m n : Fin 2) (v : V) : Z.mkQ (F.rightHook.d m n v) = 0 :=
    (Submodule.Quotient.mk_eq_zero Z).mpr (a v m n)
  have raw : tensorMap Z.mkQ (F.rawTensor U κ l) = 0 := by
    rw [rawTensor,hookRaw_map]
    funext x y z
    simp [hookRaw,hookStar,hookExterior,tensorMap,HookFrame.stress,HookFrame.axial,d]
  refine (Submodule.Quotient.mk_eq_zero Z).mp (cartesian_zero Z.mkQ _ ?_ i j k)
  intro x y z
  change tensorMap Z.mkQ (hookProject (F.rawTensor U κ l)) x y z = 0
  rw [hookProject_map,raw]
  simp [hookProject,hookSkew,spinTrace]

#print axioms XuGap.HookOrbit.vanishing
#print axioms XuGap.PointMultiplet.tensor_submodule

end XuGap
