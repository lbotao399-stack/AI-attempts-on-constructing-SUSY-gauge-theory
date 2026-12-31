import ChargeLimit.ScreenMotion

/-! Continuity of the numerical adjoint recursion and of moving Gram readings. The approximating matrices may be indefinite. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Physical GNS
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
variable {ι : Type} {l : Filter ι} {x y' : ι → Formal} {u v : Formal}
variable {A C : ι → GNS.End} {a c : GNS.End} {r : ι → ℂ}

variable {M : ι → Word → ℂ}

def Wordwise (l : Filter ι) (M : ι → Word → ℂ) (m : Word → ℂ) :=
  ∀ b, Tendsto (fun i => M i b) l (𝓝 (m b))

lemma Wordwise.pair (h : Wordwise l M m) (d e : Word) :
    Tendsto (fun i => entry (M i) d e) l (𝓝 (entry m d e)) := by
  induction d generalizing e with
  | nil => exact h e
  | cons f d ih =>
    rcases f with ⟨a,b⟩
    simp only [entry]
    exact tendsto_finsetSum _ fun j _ => (ih ((j,mirror b)::e)).const_mul _

lemma padded (K : MatrixEntry) {s t : Finset Word} (hu : u.support ⊆ s) (hv : v.support ⊆ t) :
    GNS.gram K u v = ∑ d ∈ s, ∑ e ∈ t, star (u d) * v e * K d e := by
  unfold GNS.gram
  rw [Finsupp.sum_of_support_subset u hu _ (by intro i _; simp)]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finsupp.sum_of_support_subset v hv _ (by intro i _; simp)

lemma Wordwise.gram (h : Wordwise l M m) (hx : Motion l x u) (hy : Motion l y' v) :
    Tendsto (fun i => GNS.gram (entry (M i)) (x i) (y' i)) l (𝓝 (GNS.gram (entry m) u v)) := by
  obtain ⟨s,hs,hf⟩ := hx.shared
  obtain ⟨t,ht,hg⟩ := hy.shared
  have he (i : ι) := padded (entry (M i)) (hf i) (hg i)
  simp only [he,padded (entry m) hs ht]
  exact tendsto_finsetSum _ fun d _ => tendsto_finsetSum _ fun e _ =>
    ((hx.limit d).star.mul (hy.limit e)).mul (h.pair d e)

lemma Wordwise.square (h : Wordwise l M m) (hx : Motion l x u) :
    Tendsto (fun i => GNS.square (M i) (x i)) l (𝓝 (GNS.square m u)) :=
  (Complex.continuous_re.tendsto _).comp (h.gram hx hx)

lemma Wordwise.real (h : Wordwise l M m) (hx : Motion l x u) :
    Tendsto (fun i => (readSum (M i) (x i)).re) l (𝓝 (readSum m u).re) := by
  simp only [read_gram]
  exact (Complex.continuous_re.tendsto _).comp (h.gram (steady (ket [])) hx)

end ChargeLimit.Screen
