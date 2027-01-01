import NativeWindow.Labels

/-! The original averaged scalar is pulled back along the same projection. Each of its three conditions keeps its own quantifier order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}

theorem stay (p : Tendsto m atTop atTop) (v : Label) :
    ∀ᶠ i in atTop, window (m i) v = v := by
  obtain ⟨d,h⟩ := exists_dim v
  filter_upwards [p.eventually (eventually_ge_atTop d)] with i t
  exact window_fixes (dim_mono t h)

theorem shifted (m : ℕ → ℕ) (e : Respect D) (a : ScalarTranslation D) :
    ScalarTranslation (notes D m) := by
  filter_upwards [a] with i h
  intro v g δ q t
  filter_upwards [h _ (e.1 (m i) v g) δ q t] with N p
  intro f c y
  exact p f (cut_inside c (m i)) (cut_inside y (m i))

theorem mirrored (m : ℕ → ℕ) (e : Respect D) (a : ScalarReflection D) :
    ScalarReflection (notes D m) := by
  filter_upwards [a] with i h
  intro v g μ δ f t w
  change Tendsto (fun N => D.z i N (window (m i) (D.θ μ v)) (reflT μ f) -
    star (D.z i N (window (m i) v) f)) _ _
  rw [e.2]
  exact h _ (e.1 (m i) v g) μ δ f t (cut_inside w (m i))

theorem centred (p : Tendsto m atTop atTop) (a : ScalarCentred D) :
    ScalarCentred (notes D m) := by
  intro v g
  obtain ⟨r,h⟩ := a v g
  refine ⟨r,fun ρ δ t => ?_⟩
  obtain ⟨C,b⟩ := h ρ δ t
  refine ⟨C,?_⟩
  filter_upwards [stay p v,b] with i u y
  filter_upwards [y] with N q
  intro c f s j k
  change ‖wordVal (truncate D.R m) (scalar m D.z) i N [(v,f)]‖ ≤ C
  rw [cut_plain,show cut (m i) [(v,f)] = [(v,f)] by simp [cut,mark,u]]
  exact q c f s j k

theorem scalars (p : Tendsto m atTop atTop) (e : Respect D) (a : ScalarConditions D) :
    ScalarConditions (notes D m) :=
  ⟨shifted m e a.translation,mirrored m e a.reflection,centred p a.centred⟩

end NativeWindow

#print axioms NativeWindow.stay
#print axioms NativeWindow.shifted
#print axioms NativeWindow.mirrored
#print axioms NativeWindow.centred
#print axioms NativeWindow.scalars
