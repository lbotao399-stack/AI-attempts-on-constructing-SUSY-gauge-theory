import ChargeLimit.ScreenMotion

/-! An insertion may vary with the measured coefficients. Composition applies at each cutoff before the limit. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {ι : Type} {l : Filter ι} {x y' : ι → Formal} {u v : Formal}
variable {A C : ι → GNS.End} {a c : GNS.End} {r : ι → ℂ}

def Moves (l : Filter ι) (A : ι → GNS.End) (a : GNS.End) : Prop :=
  ∀ ⦃x : ι → Formal⦄ ⦃u : Formal⦄, Motion l x u → Motion l (fun i => A i (x i)) (a u)

lemma over_set (a : GNS.End) {s : Finset Word} (h : v.support ⊆ s) :
    a v = ∑ b ∈ s, v b • a (ket b) := by
  have hs : v = ∑ b ∈ s, v b • ket b := by
    have he := v.sum_of_support_subset h Finsupp.single (fun i _ => Finsupp.single_zero _)
    simpa only [Finsupp.sum_single,GNS.single_eq] using he
  conv_lhs => rw [hs]
  simp only [map_sum,map_smul]

lemma constant (a : GNS.End) : Moves l (fun _ => a) a := by
  intro x u hx
  obtain ⟨s,hs,hf⟩ := hx.shared
  rw [over_set a hs]
  simp only [show ∀ i, a (x i) = ∑ b ∈ s, x i b • a (ket b) from fun i => over_set a (hf i)]
  exact motion_sum s (fun b => (steady (a (ket b))).smul (hx.limit b))

lemma Moves.add (ha : Moves l A a) (hc : Moves l C c) :
    Moves l (fun i => A i + C i) (a+c) :=
  fun {_ _} hx => (ha hx).add (hc hx)

lemma Moves.sub (ha : Moves l A a) (hc : Moves l C c) :
    Moves l (fun i => A i - C i) (a-c) :=
  fun {_ _} hx => (ha hx).sub (hc hx)

lemma Moves.smul (ha : Moves l A a) (hr : Tendsto r l (𝓝 z)) :
    Moves l (fun i => r i • A i) (z • a) :=
  fun {_ _} hx => (ha hx).smul hr

lemma Moves.mul (ha : Moves l A a) (hc : Moves l C c) :
    Moves l (fun i => A i * C i) (a*c) :=
  fun {_ _} hx => ha (hc hx)

lemma Moves.delta (ha : Moves l A a) (hc : Moves l C c) (z : ℂ) :
    Moves l (fun i => δ (A i) (C i) z) (δ a c z) :=
  (ha.mul hc).sub ((hc.mul ha).smul (tendsto_const_nhds (x:=z)))

lemma moves_sum {α : Type} [Fintype α] {F : ι → α → GNS.End} {G : α → GNS.End}
    (h : ∀ j, Moves l (fun i => F i j) (G j)) :
    Moves l (fun i => ∑ j, F i j) (∑ j, G j) := by
  intro x u hx
  simp only [LinearMap.sum_apply]
  exact motion_sum Finset.univ (fun j => h j hx)

end ChargeLimit.Screen
