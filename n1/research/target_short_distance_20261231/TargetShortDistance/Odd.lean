import TargetShortDistance.Clauses
import TargetShortDistance.WickNear

/-! The same normalized fermionic labels and the same windows for every subword. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

abbrev Components := ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ

def odd (C : Components) (n : ℕ) (i : Fin 4) : Field → ℂ
  | .bilinear _ => 0
  | .strength μ ν α => C n i μ ν α

theorem only_odd (C : Components) (n : ℕ) (i : Fin 4) (u : Field) :
    odd C n i u ≠ 0 → u.fermionic := by
  cases u <;> simp [odd,Field.fermionic]

def odd4 (j : (Field → ℂ) →ₗ[ℂ] V) (C : Components) (s : Scales) (p n : ℕ) : Word V :=
  word (fun i => j (odd C n i)) (tests s n (window p))

def odd2 (j : (Field → ℂ) →ₗ[ℂ] V) (C : Components) (s : Scales) (p : ℕ)
    (i k : Fin 4) (n : ℕ) : Word V :=
  [(j (odd C n i),pack s n (window p i)),(j (odd C n k),pack s n (window p k))]

theorem windows (p : ℕ) : Layout 4 (window p) :=
  ⟨fun _ => testAt_compact _ _,window_bound p,fun _ _ e => window_sep p e⟩

omit [AddCommGroup V] [Module ℂ V] in
theorem slab_two {R : ℝ} {a b : Test} (h : Separated a b) (ha : Below R a) (hb : Below R b)
    (v u : V) : Slab R [(v,a),(u,b)] :=
  (Layout.two h ha hb).slab ![v,u]

/-- Only cutoffs n and fixed integer separations occur in these estimates.
The narrow-window index p comes first. -/
structure OddBounds (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V)
    (s : Scales) (C : Components) (B F : Two) (p : ℕ) : Prop where
  fourth : Bounds o G s 4 (odd4 j C s p) (four B F p)
  pairs : ∀ i k, i < k → Bounds o G s 4 (odd2 j C s p i k) (two B F p i k)

theorem wick {s : Scales} {C : Components} {B F : Two} {b f : ℂ}
    (hb : Axis B b 4) (hf : Axis F f 3) (sb : b ≠ 0) (sf : f ≠ 0)
    (h : ∃ᶠ p in atTop, OddBounds o G j s C B F p) : WickClaim o G j := by
  obtain ⟨p,H,ne⟩ := (h.and_eventually (profile_defect hb hf sb sf)).exists
  refine ⟨odd C,fun n => tests s n (window p),four B F p,two B F p,only_odd C,
    fun n _ _ e => pack_sep s n (window_sep p e),H.fourth.settles ?_,?_,ne⟩
  · exact fun n => ((windows p).packed s n).slab _
  intro i k e
  apply (H.pairs i k e).settles
  intro n
  exact slab_two (pack_sep s n (window_sep p e)) ((window_bound p i).pack s n)
    ((window_bound p k).pack s n) _ _

end
end TargetReconstruction.ShortTest
