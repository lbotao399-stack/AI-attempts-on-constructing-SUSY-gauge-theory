import LocalBounds.WilsonColumns
/-! Extract coefficient identities from tested asymptotic identities.
A simultaneous projection on the coefficient index removes every
linear ambiguity which is invisible at order one. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

variable {f g h : ℝ → ℂ} {d : Fin n → ℂ}

def Compose.weakTrace (c : Fin n → ℝ → ℂ) (a : Fin n → ℂ) (f : ℝ → ℂ) : Prop :=
  Tendsto (fun t => f t - wilsonTrace c a t) atTop (𝓝 0)

theorem Compose.weak_sum (u : weakTrace c a f) (v : weakTrace c b g) :
    weakTrace c (a+b) (f+g) := by
  have e := Tendsto.add u v
  rw [zero_add] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [map_add,Pi.add_apply]
  abel_nf

theorem Compose.weak_multiple (u : weakTrace c a f) (r : ℂ) :
    weakTrace c (r • a) (r • f) := by
  have e := Tendsto.const_smul u r
  rw [smul_zero] at e
  refine e.congr' (Eventually.of_forall fun t => ?_)
  simp only [map_smul,Pi.smul_apply,smul_sub]

theorem Compose.weak_shift (u : weakTrace c a f)
    (e : Tendsto (fun t => g t - f t) atTop (𝓝 0)) : weakTrace c a g := by
  have t := e.add u
  rw [zero_add] at t
  refine t.congr' (Eventually.of_forall fun s => ?_)
  abel_nf

theorem Compose.weak_detect (u : weakTrace c a f) (v : weakTrace c b g)
    (e : Tendsto (fun t => f t - g t) atTop (𝓝 0)) : reduceRow c a = reduceRow c b := by
  have t := Tendsto.sub (weak_shift v e) u
  rw [sub_zero] at t
  refine reduce_equal (t.congr' (Eventually.of_forall fun s => ?_))
  abel_nf

theorem Compose.weak_word {U : Type} (M : AngularWord P U) (x : U) (j : I) :
    weakTrace M.c (fun i => P.eval j (M.field x i)) (M.test x j) :=
  M.rem x j

def Compose.reducedWord {U : Type} (M : AngularWord P U) : AngularWord P U where
  n := M.n
  c := M.c
  test := M.test
  field x := reduceFields M.c (M.field x)
  rem x j := by
    have t := (M.rem x j).add (reduce_evaluation_small M.c (M.field x) (P.eval j))
    rw [zero_add] at t
    refine t.congr' (Eventually.of_forall fun s => ?_)
    simp only [smul_eq_mul]
    abel_nf

theorem Compose.reduced_part {U : Type} (M : AngularWord P U) (fp : FinitePart) (x : U) :
    (reducedWord M).part fp x = M.part fp x := by
  apply P.detects
  intro j
  rw [← AngularWord.test_part,← AngularWord.test_part]
  rfl

theorem Compose.reduced_word_sum {U H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : AngularWord P U) (x : U) (l : V →ₗ[ℂ] H) :
    Tendsto (fun t => l (M.localSum x t) - l ((reducedWord M).localSum x t))
      atTop (𝓝 0) := by
  simpa only [map_sub] using reduce_norm_small M.c (M.field x) l

#print axioms XuGap.Compose.weak_sum
#print axioms XuGap.Compose.weak_multiple
#print axioms XuGap.Compose.weak_shift
#print axioms XuGap.Compose.weak_detect
#print axioms XuGap.Compose.weak_word
#print axioms XuGap.Compose.reduced_part
#print axioms XuGap.Compose.reduced_word_sum
end XuGap
