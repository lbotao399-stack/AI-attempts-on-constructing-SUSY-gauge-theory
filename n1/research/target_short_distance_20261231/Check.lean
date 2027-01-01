import TargetShortDistance.Witness
import TargetWindowComparison.FiniteRoot

/-! Simultaneous client of the native average theorem and the short-distance comparison. -/

namespace ShortAudit
open TargetReconstruction TargetReconstruction.ShortTest Paper Complex MeasureTheory Filter
open scoped Topology ComplexConjugate ComplexOrder

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

example (c : ℝ) (h : c ≠ 0) : (gram (spot (freePlane c))).PosDef := gram_positive h

example (c : ℝ) (h : c ≠ 0) {s : Scales} (a : Running s) :
    ∀ᶠ p in atTop, contraction a.limitRow (average2 (freePlane c) p) ≠ 0 :=
  actual_rank h a

example (b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ᶠ p in atTop, four (magneticK b) (spinK c) p ≠
      prediction (two (magneticK b) (spinK c) p) :=
  profile_defect (magnetic_axis b) (spin_axis c) hb (mul_ne_zero two_ne_zero hc)

example {s : Scales} (a : Running s) (h : Away G) (p k n : ℕ)
    (e : a.β n ≠ 0 ∧ (a.C n).det ≠ 0) :
    value G (echo o s 2 (physical j s p) k n) =
      both (a.coeff n) (doubles o G j a p k n) := double_eq h o a j p k n e

example (E : Euclidean o G) (e : Estimates o G j) : ShortDistance o G j := step22 E e

example {T : Theory V} {W : Wightman o T} {S : Type} [MeasurableSpace S]
    {P : Measure S} {F : S → Theory V} (hc : Continues T G) (dec : Decomposes o T W P F)
    (E : Euclidean o G) (e : Estimates o G j) :
    ∀ᵐ u ∂P, LogarithmicPair ((F u).seen j) ∧ WickDefect ((F u).seen j) :=
  step22_sector hc dec E e

example {o' : Ops (Field → ℂ)} {d : Fin 4 → Module.End ℂ V}
    {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ} {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+}
    {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (span : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (limit : LatticeLimit G j c N a β Z) (E : Euclidean o G)
    (label : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (e : Estimates o G j) : Paper.SuperYangMills :=
  ShortTest.root span limit E label laws flux e.data

example (E : Away G) (x : PointTests o G j) : ShortDistance o G j :=
  point_short E x

variable {T : ShortTest.Sequence} {o' : Ops Label}

example (L : T.converges G j) (E : Away G) {w : Word Label} (h : Decreasing w) :
    Tendsto (T.read w) stages (𝓝 (value G (liftWord j w))) := read_limit L E h

example (L : T.converges G j) (E : Away G) (H : TargetLabels o o' j)
    (x : LatticeTests T o') : ShortDistance o G j := lattice_short L E H x

example {d : Fin 4 → Module.End ℂ V} {δ : Fin 2 → Module.End ℂ V} {z y w : ℂ}
    (span : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (L : T.converges G j) (E : Euclidean o G) (H : TargetLabels o o' j)
    (laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (flux : UpperFluxLaws o G j δ z y) (x : LatticeTests T o') : Paper.SuperYangMills :=
  lattice_root span L E H laws flux x

end ShortAudit
