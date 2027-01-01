import TargetShortDistance.Pack

/-! A separated compact list of profiles gives a slab at every cutoff. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ}

structure Layout (R : ℝ) (f : Fin m → Test) : Prop where
  compact : ∀ i, HasCompactSupport (f i)
  upper : ∀ i, Below R (f i)
  sep : ∀ i k, i < k → Separated (f i) (f k)

def word (v : Fin m → V) (f : Fin m → Test) : Word V := List.ofFn fun i => (v i,f i)

def tests (s : Scales) (n : ℕ) (f : Fin m → Test) : Fin m → Test := fun i => pack s n (f i)

variable {R : ℝ} {f : Fin m → Test}

omit [AddCommGroup V] [Module ℂ V] in
theorem Layout.slab (h : Layout R f) (v : Fin m → V) : Slab R (word v f) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact h.compact i
  · exact List.pairwise_ofFn.mpr fun {i k} h' => (h.sep i k h').2.2
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact h.upper i

theorem Layout.packed (h : Layout R f) (s : Scales) (n : ℕ) : Layout (R * s.r n) (tests s n f) :=
  ⟨fun i => compact_packed _ _ (h.compact i),fun i => (h.upper i).pack s n,
    fun i k e => pack_sep _ _ (h.sep i k e)⟩

theorem Layout.two {a b : Test} (e : Separated a b) (ha : Below R a) (hb : Below R b) :
    Layout R ![a,b] := by
  constructor
  · intro i
    fin_cases i
    · exact e.1
    · exact e.2.1
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i k hik
    fin_cases i <;> fin_cases k <;> first | exact e | contradiction

theorem Layout.settles (h : Layout R f) {s : Scales} {v : ℕ → Fin m → V} {a : ℂ}
    (b : Bounds o G s R (fun n => word (v n) (tests s n f)) a) :
    Settles o G (fun n => word (v n) (tests s n f)) a :=
  b.settles fun n => (h.packed s n).slab _

end
end TargetReconstruction.ShortTest
