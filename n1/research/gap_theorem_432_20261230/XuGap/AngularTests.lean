import XuGap.FinitePart

/-!
# Taking angular tests before the finite part

Use the Euclidean mean and smooth one-form tests after angular
integration by parts. The Wilson error below is only tested against
fixed smooth angular modes and fixed separated spectators. It need
not have a small angular derivative.
-/

open Filter Topology MeasureTheory

noncomputable section

namespace XuGap

/-- I includes finite linear combinations of separated probes. -/
structure Separated (I V : Type*) [AddCommGroup V] [Module ℂ V] where
  eval : I → V →ₗ[ℂ] ℂ
  detects : ∀ {v w}, (∀ i, eval i v = eval i w) → v = w

/-- An angular test a can be the constant test, a smooth mode,
or a test of one component of a one-form. The variable t is −log r. -/
structure AngularWord {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Separated I V) (A : Type*) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  field : A → Fin n → V
  test : A → I → ℝ → ℂ
  rem : ∀ a i, Tendsto
    (fun t => test a i t - ∑ k, c k t • P.eval i (field a k)) atTop (𝓝 0)

variable {I V A B : Type*} [AddCommGroup V] [Module ℂ V]
  {P : Separated I V} (F : FinitePart)

def AngularWord.part (W : AngularWord P A) (a : A) : V :=
  ∑ k, F.value (W.c k) • W.field a k

theorem FinitePart.scalar {x : ℝ → ℂ} {v : ℂ}
    (h : F.HasValue x v) : F.value x = v := h (ContinuousLinearMap.id ℂ ℂ)

theorem AngularWord.test_part (W : AngularWord P A) (a : A) (i : I) :
    F.value (W.test a i) = P.eval i (W.part F a) := by
  have e := F.limit (W.rem a i)
  change F.value (W.test a i - (fun t => ∑ k, W.c k t • P.eval i (W.field a k))) = 0 at e
  rw [map_sub, sub_eq_zero] at e
  rw [e, AngularWord.part, map_sum]
  simp only [map_smul]
  exact F.scalar (F.expansion Finset.univ W.c (fun k => P.eval i (W.field a k)))

theorem FinitePart.eventual {x y : ℝ → ℂ} (h : x =ᶠ[atTop] y) :
    F.value x = F.value y := by
  have z : x - y =ᶠ[atTop] (fun _ => (0 : ℂ)) := by
    filter_upwards [h] with t ht
    simp only [Pi.sub_apply, ht, sub_self]
  exact sub_eq_zero.mp ((map_sub F.value x y).symm.trans
    (F.limit (tendsto_const_nhds.congr' z.symm)))

/-- The zero angular mode of qU = ∂Φ. The same operation also
passes a single separated identity through the finite part. -/
theorem AngularWord.mean_relation (U : AngularWord P A) (Φ : AngularWord P B)
    (a : A) (b : B) (q p : Module.End ℂ V) (Q T : I → I)
    (hq : ∀ i v, P.eval i (q v) = P.eval (Q i) v)
    (hp : ∀ i v, P.eval i (p v) = P.eval (T i) v)
    (h : ∀ i, U.test a (Q i) =ᶠ[atTop] Φ.test b (T i)) :
    q (U.part F a) = p (Φ.part F b) := by
  apply P.detects
  intro i
  rw [hq, hp, ← U.test_part, ← Φ.test_part]
  exact F.eventual (h i)

variable {Z : Type*} [AddCommGroup Z] [Module ℂ Z]

/-- Keep all dotted directions in a single map before taking ∂. -/
def AngularWord.linear (W : AngularWord P (B × Z)) (b : B)
    (L : B → I → ℝ → Z →ₗ[ℂ] ℂ)
    (h : ∀ b i z, W.test (b,z) i =ᶠ[atTop] fun t => L b i t z) : Z →ₗ[ℂ] V where
  toFun z := W.part F (b,z)
  map_add' z u := by
    apply P.detects
    intro i
    rw [map_add, ← W.test_part, ← W.test_part, ← W.test_part, ← map_add]
    apply F.eventual
    filter_upwards [h b i (z+u), h b i z, h b i u] with t hz h₁ h₂
    simp only [Pi.add_apply, hz, h₁, h₂, map_add]
  map_smul' c z := by
    apply P.detects
    intro i
    rw [map_smul, ← W.test_part, ← W.test_part]
    simp only [RingHom.id_apply, ← map_smul]
    apply F.eventual
    filter_upwards [h b i (c • z), h b i z] with t hc hz
    simp only [Pi.smul_apply, hc, hz, map_smul]

omit [AddCommGroup Z] [Module ℂ Z] in
theorem AngularWord.motion (U : AngularWord P A) (N : AngularWord P (B × Z))
    (M : AngularWord P B) (a : A) (b : B) (z : Z)
    (p q : Module.End ℂ V) (T Q : I → I)
    (hp : ∀ i v, P.eval i (p v) = P.eval (T i) v)
    (hq : ∀ i v, P.eval i (q v) = P.eval (Q i) v)
    (h : ∀ i, U.test a i =ᶠ[atTop] N.test (b,z) (T i) + M.test b (Q i)) :
    U.part F a = p (N.part F (b,z)) + q (M.part F b) := by
  apply P.detects
  intro i
  rw [map_add, hp, hq, ← U.test_part, ← N.test_part, ← M.test_part, ← map_add]
  exact F.eventual (h i)

/-- Covariance only on the local coefficients. -/
theorem AngularWord.covariance (W : AngularWord P B) (S : Module.End ℂ V)
    (T : B → B) (c : ℂ) (h : ∀ b k, S (W.field b k) = c • W.field (T b) k) (b : B) :
    S (W.part F b) = c • W.part F (T b) := by
  simp only [AngularWord.part, map_sum, map_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

end XuGap
