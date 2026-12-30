import WardDag.Model
import XuGap.AngularColumn

/-! Words with exact tests, in upstream's types (T10). -/

noncomputable section

open scoped ComplexConjugate

open Complex Filter Topology

namespace GoT.WardLib.SheetTests

open GoT Ward

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A B : Type}

/-- Transfer of an operator to the probes. The tail remembers the old probe. -/
def push (q : Module.End ℂ V) (l : List (Module.Dual ℂ V)) : List (Module.Dual ℂ V) := (l.headD 0).comp q :: l

theorem push_eval (q : Module.End ℂ V) (l v) : (probes V).eval l (q v) = (probes V).eval (push q l) v := rfl

theorem push_injective (q : Module.End ℂ V) : Function.Injective (push q) := fun _ _ h => (List.cons.inj h).2

/-- A word with given coefficients and fields, and prescribed values on the transferred probes. -/
theorem prescribe (q : Module.End ℂ V) {n : ℕ} (c : Fin n → ℝ → ℂ) (field : B → Fin n → V)
    (g : B → List (Module.Dual ℂ V) → ℝ → ℂ)
    (h : ∀ b i, Tendsto (fun t => g b i t - ∑ k, c k t • (probes V).eval i (q (field b k))) atTop (𝓝 0)) :
    ∃ test rem, ∀ b i, (⟨n, c, field, test, rem⟩ : XuGap.AngularWord (probes V) B).test b (push q i) = g b i := by
  classical
  let test : B → List (Module.Dual ℂ V) → ℝ → ℂ := fun b j =>
    if e : ∃ i, push q i = j then g b e.choose
    else fun t => ∑ k, c k t • (probes V).eval j (field b k)
  have ht (b i) : test b (push q i) = g b i := by
    have e : ∃ i', push q i' = push q i := ⟨i, rfl⟩
    simp only [test, dif_pos e]
    rw [push_injective q e.choose_spec]
  refine ⟨test, fun b j => ?_, ht⟩
  by_cases e : ∃ i, push q i = j
  · obtain ⟨i, rfl⟩ := e
    rw [ht]
    exact h b i
  · simp only [test, dif_neg e, sub_self]
    exact tendsto_const_nhds

/-- Only the tests of the word with coefficients `c` and fields `field` are chosen. -/
theorem motion (p q : Module.End ℂ V) (d : B → A) (N : XuGap.AngularWord (probes V) B)
    (U : XuGap.AngularWord (probes V) A) {n : ℕ} (c : Fin n → ℝ → ℂ) (field : B → Fin n → V)
    (h : ∀ b (f : Module.Dual ℂ V), Tendsto (fun t => f (U.localSum (d b) t - p (N.localSum b t)
      - q (∑ k, c k t • field b k))) atTop (𝓝 0)) :
    ∃ test rem, ∀ b i, U.test (d b) i = N.test b (push p i) +
      (⟨n, c, field, test, rem⟩ : XuGap.AngularWord (probes V) B).test b (push q i) := by
  obtain ⟨test, rem, hM⟩ := prescribe q c field (fun b i => U.test (d b) i - N.test b (push p i))
    fun b i => by
      have k := ((U.rem (d b) i).sub (N.rem b (push p i))).add (h b (i.headD 0))
      simp only [sub_zero, add_zero] at k
      refine k.congr fun t => ?_
      simp only [XuGap.AngularWord.localSum, probes, push, List.headD_cons, Pi.sub_apply, map_sub, map_sum, map_smul,
        LinearMap.comp_apply]
      ring
  exact ⟨test, rem, fun b i => by rw [hM]; abel⟩

theorem mean (p q : Module.End ℂ V) (Φ : XuGap.AngularWord (probes V) Unit) {n : ℕ}
    (c : Fin n → ℝ → ℂ) (field : Unit → Fin n → V)
    (h : ∀ f : Module.Dual ℂ V, Tendsto (fun t => f (p (Φ.localSum () t) - q (∑ k, c k t • field () k))) atTop (𝓝 0)) :
    ∃ test rem, ∀ i, (⟨n, c, field, test, rem⟩ : XuGap.AngularWord (probes V) Unit).test () (push q i) =
      Φ.test () (push p i) := by
  obtain ⟨test, rem, hU⟩ := prescribe q c field (fun _ i => Φ.test () (push p i))
    fun b i => by
      have k := (Φ.rem () (push p i)).add (h (i.headD 0))
      simp only [add_zero] at k
      refine k.congr fun t => ?_
      simp only [XuGap.AngularWord.localSum, probes, push, List.headD_cons, map_sub, map_sum, map_smul,
        LinearMap.comp_apply]
      ring
  exact ⟨test, rem, hU ()⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A family in a finite-dimensional space of maps `F → V`, read at points `ev a`, is a word with exact tests. -/
theorem word {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (G : ℝ → F →ₗ[ℂ] V)
    (Y : Submodule ℂ V) [FiniteDimensional ℂ Y] (h : ∀ t e, G t e ∈ Y) (ev : A → F) :
    ∃ W : XuGap.AngularWord (probes V) A, (∀ a t, W.localSum a t = G t (ev a)) ∧
      ∀ a i t, W.test a i t = (probes V).eval i (G t (ev a)) := by
  let G' (t : ℝ) : F →ₗ[ℂ] Y := (G t).codRestrict Y (h t)
  let b := Module.finBasis ℂ (F →ₗ[ℂ] Y)
  have s (a : A) (t : ℝ) : ∑ k, b.repr (G' t) k • ((b k (ev a) : Y) : V) = G t (ev a) := by
    have := congrArg (fun X : F →ₗ[ℂ] Y => ((X (ev a) : Y) : V)) (b.sum_repr (G' t))
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul] using! this
  refine ⟨⟨_, fun k t => b.repr (G' t) k, fun a k => (b k (ev a) : Y), fun a i t => (probes V).eval i (G t (ev a)),
    fun a i => ?_⟩, s, fun _ _ _ => rfl⟩
  refine tendsto_const_nhds.congr fun t => ?_
  beta_reduce
  rw [← s a t, map_sum]
  simp only [map_smul, sub_self]

/-- A linear family with values in one finite-dimensional space is a word, with exact tests. -/
theorem family (G : ℝ → E →ₗ[ℂ] V) (Y : Submodule ℂ V) [FiniteDimensional ℂ Y] (h : ∀ t e, G t e ∈ Y) :
    ∃ W : XuGap.AngularWord (probes V) E, ∀ e t, W.localSum e t = G t e :=
  let ⟨W, a, _⟩ := word G Y h id
  ⟨W, a⟩

/-- The same with one more linear argument. -/
theorem column (G : ℝ → E →ₗ[ℂ] XuGap.WeylPair →ₗ[ℂ] V) (Y : Submodule ℂ V) [FiniteDimensional ℂ Y]
    (h : ∀ t e z, G t e z ∈ Y) :
    ∃ K : XuGap.AngularColumn (probes V) E, ∀ e z t, K.N.localSum (e, z) t = G t e z := by
  obtain ⟨W, a, b⟩ := word (fun t => TensorProduct.lift (G t)) Y (fun t x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e z => simpa using h t e z
    | add x y hx hy => rw [map_add]; exact add_mem hx hy) fun x : E × XuGap.WeylPair => x.1 ⊗ₜ[ℂ] x.2
  refine ⟨⟨W, fun e i t => (probes V).eval i ∘ₗ G t e, fun e i z => Eventually.of_forall fun t => ?_⟩, fun e z t => ?_⟩
  · rw [b]; simp
  · rw [a]; simp

end GoT.WardLib.SheetTests
