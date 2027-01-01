import TargetWindowComparison.Lattice

/-! Read a physical word at finite cutoff and recover its exact Euclidean value in the iterated limit. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

def liftWord (j : Label →ₗ[ℂ] V) (w : Word Label) : Word V := w.map fun e => (j e.1,e.2)

def Sequence.read (T : Sequence) (w : Word Label) : ℕ × ℕ → ℂ :=
  T.reading (fun i => (w.get i).1) (fun i => (w.get i).2)

theorem word_get (w : Word Label) :
    word (fun i => (w.get i).1) (fun i => (w.get i).2) = w := by
  change List.ofFn w.get = w
  exact List.ofFn_get w

theorem lift_ofFn {m : ℕ} (j : Label →ₗ[ℂ] V) (x : Fin m → Label) (f : Fin m → Test) :
    liftWord j (word x f) = word (fun i => j (x i)) f := by
  rw [liftWord,word,List.map_ofFn]
  rfl

theorem read_limit {T : Sequence} (L : T.converges G j) (E : Away G)
    {w : Word Label} (h : Decreasing w) :
    Tendsto (T.read w) stages (𝓝 (value G (liftWord j w))) := by
  have hh := h
  rw [← word_get w] at hh
  obtain ⟨_,e⟩ := of_order hh
  have k := reading_limit L E e (fun i => (w.get i).1)
  rw [← lift_ofFn,word_get] at k
  exact k

variable {ι : Type} {l : Filter ι}

def Reads (T : Sequence) (l : Filter ι) (w : ι → Word Label) (a : ℂ) : Prop :=
  Tendsto (fun i : ι × (ℕ × ℕ) => T.read (w i.1) i.2) (l.curry stages) (𝓝 a)

/-- No diagonal exchange of the cutoff, period, window scale or distance. -/
theorem restrict_limit {κ : Type} {m : Filter κ} [m.NeBot] {f : ι → κ → ℂ} {g : ι → ℂ} {a : ℂ}
    (h : Tendsto (fun x : ι × κ => f x.1 x.2) (l.curry m) (𝓝 a))
    (t : ∀ i, Tendsto (f i) m (𝓝 (g i))) : Tendsto g l (𝓝 a) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hp
  filter_upwards [Filter.eventually_curry_iff.mp (h _ (half_pos hp))] with i hi
  obtain ⟨r,hr,e⟩ := (hi.and (Metric.tendsto_nhds.mp (t i) _ (half_pos hp))).exists
  exact lt_of_le_of_lt (dist_triangle (g i) (f i r) a) (by rw [dist_comm (g i)]; linarith)

theorem Reads.limit {T : Sequence} (L : T.converges G j) (E : Away G)
    {w : ι → Word Label} {a : ℂ} (h : Reads T l w a) (hw : ∀ i, Decreasing (w i)) :
    Tendsto (fun i => value G (liftWord j (w i))) l (𝓝 a) := by
  letI : stages.NeBot := by
    constructor
    intro e
    have hf : ∀ᶠ _ in stages, False := by rw [e]; simp
    obtain ⟨_,h'⟩ := (staged.mp hf).exists
    exact h'.exists.choose_spec
  exact restrict_limit (f := fun i => T.read (w i)) h fun i => read_limit L E (hw i)

end
end TargetReconstruction.ShortTest
