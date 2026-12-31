import ChargeLimit.ScreenFlow
import ChargeLimit.ScreenGram

/-! Moving scalar tests for every local insertion. The finite and limiting lists may use different current coefficients. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {ι : Type} {l : Filter ι} {x y' : ι → Formal} {u v : Formal}
variable {A C : ι → GNS.End} {a c : GNS.End} {r : ι → ℂ}

variable {Z Y W : ι → ℂ} {M : ι → Word → ℂ}

lemma moves_nested {J K : ι → ℕ → GNS.End} {j k : ℕ → GNS.End}
    (hJ : ∀ r, Moves l (fun i => J i r) (j r)) (hK : ∀ r, Moves l (fun i => K i r) (k r))
    (n : ℕ) (d : Paper.Field) (f : Test) :
    Moves l (fun i => Ward.bracket (J i) (K i) n d f) (Ward.bracket j k n d f) := by
  let r := innerIndex n
  let t := outerIndex n
  let s := Physical.sign (parity d)
  have h := constant (l:=l) (prepend d f)
  exact ((hJ t).delta ((hK r).delta h s) (-s)).add ((hK t).delta ((hJ r).delta h s) (-s))

lemma moves_response (hw : Tendsto W l (𝓝 w)) (α : Fin 2) (b : Bool) (f : Test) :
    Moves l (fun i => Ward.response (W i) α b f) (Ward.response w α b f) := by
  cases b
  · exact constant 0
  simp only [Ward.response,if_true]
  exact (constant _).smul hw

theorem moves_equation (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y))
    (hw : Tendsto W l (𝓝 w)) (n : ℕ) (f : Test) (s : Physical.Slot) :
    Moves l (fun i => Ward.equation (Z i) (Y i) (W i) n f s) (Ward.equation z y w n f s) := by
  cases s with
  | div α =>
    simp only [Ward.equation]
    exact moves_sum fun μ => moves_current hz hy μ α (partialTest f μ)
  | single α b =>
    exact ((moves_left hz hy α (innerIndex n)).delta (constant (prepend (.bilinear b) f)) 1).sub
      (moves_response hw α b f)
  | mixed α β d =>
    exact (moves_nested (moves_left hz hy α) (moves_right hz hy β) n d f).sub
      (constant (Ward.momentum (mixedWeight α β) d f))
  | pure α β d =>
    exact moves_nested (moves_left hz hy α) (moves_left hz hy β) n d f

theorem clock_limit (hm : Wordwise l M m)
    (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => Ward.vacuumTest (M i) (Z i) (Y i)) l (𝓝 (Ward.vacuumTest m z y)) :=
  hm.real ((moves_clock hz hy) (steady (ket [])))

theorem error_limit (hm : Wordwise l M m)
    (hz : Tendsto Z l (𝓝 z)) (hy : Tendsto Y l (𝓝 y)) (hw : Tendsto W l (𝓝 w))
    (n : ℕ) (f : Test) (s : Physical.Slot) :
    Tendsto (fun i => GNS.square (M i) (Ward.equation (Z i) (Y i) (W i) n f s (ket []))) l
      (𝓝 (GNS.square m (Ward.equation z y w n f s (ket [])))) :=
  hm.square ((moves_equation hz hy hw n f s) (steady (ket [])))

end ChargeLimit.Screen
