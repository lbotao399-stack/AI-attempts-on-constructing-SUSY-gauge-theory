import SelectedSector.Primary

/-! The single empty-word energy reading determines its entire
ground, spin and SUSY vacuum data before any sector is selected. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

theorem Primary.generator (j : Fin 4) :
    IsTranslationGenerator S j ((R.K.physicalLower S).P j) :=
  R.direction.generator R.time j

theorem Primary.moment (w : V) : D.moment w 0 = ⟪D.read w,R.G.P 0 (D.read w)⟫_ℂ := by
  rw [D.moment_pair]
  exact congrArg (fun v => ⟪D.read w,v⟫_ℂ) ((R.K.wordFlux S).pRead 0 w).symm

theorem Primary.vacuum (i : Fin 2) : R.G.Q i R.Ω = 0 ∧ R.G.bar i R.Ω = 0 := by
  have he := (R.moment R.empty).symm.trans R.rest
  have ht := R.G.component R.Ω i
  change ⟪R.Ω,R.G.P 0 R.Ω⟫_ℂ = 0 at he
  rw [he,Complex.zero_re,mul_zero] at ht
  constructor <;> apply norm_eq_zero.mp <;>
    nlinarith [sq_nonneg ‖R.G.Q i R.Ω‖,sq_nonneg ‖R.G.bar i R.Ω‖]

theorem Primary.ground : S.cut 0 R.Ω = R.Ω := by
  have he : R.G.P 0 R.Ω = 0 := by
    have h := congrArg (fun A : Module.End ℂ S.resolution.smooth => A R.Ω) R.G.trace.symm
    simp only [LinearMap.smul_apply,Fin.sum_univ_two,LinearMap.add_apply,Module.End.mul_apply,
      (R.vacuum _).1,(R.vacuum _).2,map_zero,zero_add,smul_eq_zero] at h
    exact h.resolve_left (by norm_num)
  let A : EnergyCut (R.G.P 0) S.cut := (R.generator 0).cutoff
  apply A.right 0 le_rfl
  intro t ht
  have hd := A.high t ht.le R.Ω
  rw [he,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at hd
  exact by_contra fun hn =>
    (not_lt_of_ge hd) (mul_pos ht (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))))

theorem Primary.fixed (g : L) (v : H) (hv : S.cut 0 v = v) : R.P.W g v = v :=
  R.turns.fixed D.dense g v hv

theorem Primary.even : R.grade.core R.Ω = R.Ω := Subtype.ext (R.fixed R.z R.Ω R.ground)

theorem Primary.dense [Countable J] :
    ∃ r : ℕ → List (Insert (Bool × W)), Dense (↑(Submodule.span ℂ
      (range (fun n => (chain (Insert.act R.M) R.Ω (r n):H)))) : Set H) :=
  compact_roster R.M R.Ω R.b (fun i => ⟨_,R.adjoint i⟩) R.basis R.ground R.reach

#print axioms XuGap.SelectedSector.Primary.generator
#print axioms XuGap.SelectedSector.Primary.moment
#print axioms XuGap.SelectedSector.Primary.vacuum
#print axioms XuGap.SelectedSector.Primary.ground
#print axioms XuGap.SelectedSector.Primary.fixed
#print axioms XuGap.SelectedSector.Primary.even
#print axioms XuGap.SelectedSector.Primary.dense
end XuGap.SelectedSector
