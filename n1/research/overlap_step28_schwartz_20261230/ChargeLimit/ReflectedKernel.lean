import ChargeLimit.ReflectionWords
import ChargeLimit.ReflectionRead

/-! Identification at the two ends of the analytic argument.
The same kernel is sampled by the Euclidean form and has the
required Minkowski word pairing as a boundary limit. -/
noncomputable section
open Paper Filter
open scoped Topology ComplexConjugate
namespace ChargeLimit.Reflection
open Ordered Physical GNS Tubes Reconstruction
variable {ε R : ℝ} {D : Data} {u v : Word}

lemma inside_cons {l : Paper.Field} {f : Test} :
    Inside R ((l,f)::u) ↔ Within R f ∧ Inside R u := by
  simp [Inside]

lemma tuple_value {k : ℕ} (D : Data) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    euclideanWord D (tuple l f) = D.get l (packetTest f) / factor l := by
  let g (a : Σ k, Fin k → Paper.Field × Test) :=
    D.get (fun i => (a.2 i).1) (packetTest fun i => (a.2 i).2) / factor (fun i => (a.2 i).1)
  exact congrArg g (List.equivSigmaTuple.apply_symm_apply ⟨k,fun i => (l i,f i)⟩)

def displaced (D : Data) (ε R : ℝ) (p : ℕ) (a b : ℂ) (v : Word) :=
  amplitude D (fun i => (v.get i).1) (packet (fun i => (v.get i).2)) ε R p a b

def kernel (D : Data) (ε R : ℝ) (u v : Word) (a b : ℂ) :=
  entry (displaced D ε R u.length a b) u v

lemma analytic_entry (h : Ordered.Regular D) (he : 0 < ε) (hR : 0 ≤ R)
    (hu : Inside R u) (hv : Inside R v) (p : ℕ) :
    AnalyticKernel (fun a b => entry (displaced D ε R p a b) u v) := by
  induction u generalizing v with
  | nil =>
    exact amplitude_kernel h _ (packet_smooth _).continuous
      (packet_compact fun i => (hv.get i).compact) he (packet_box hR hv.get) p
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    rcases inside_cons.mp hu with ⟨hf,hu⟩
    simp only [entry]
    apply analytic_sum
    intro j _
    exact (ih hu (v:=(j,mirror f)::v) (inside_cons.mpr ⟨hf.mirror,hv⟩)).const_mul _

lemma sample_entry (h : Envelope D) (he : 0 < ε) (hR : 0 ≤ R)
    (hu : Inside R u) (hv : Inside R v) (p m n j : ℕ) (hp : p = u.length + j) :
    entry (displaced D ε R p (node m) (node n)) u v =
      osEntry D (rightWord ε (speed ε R) m j u) (placeWord ε (speed ε R) p m n u.length v) := by
  induction u generalizing j v with
  | nil =>
    rw [entry]
    change displaced D ε R p (node m) (node n) v =
      euclideanWord D (placeWord ε (speed ε R) p m n 0 v)
    rw [displaced,place_tuple,tuple_value,amplitude_node h _ he hR hv.get]
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    rcases inside_cons.mp hu with ⟨hf,hu⟩
    rw [entry,rightWord,place_cons,osEntry]
    refine Finset.sum_congr rfl fun i _ => congrArg (conjugation l i * ·) ?_
    rw [ih hu (v:=(i,mirror f)::v) (inside_cons.mpr ⟨hf.mirror,hv⟩) (j+1)
      (by simp [hp,Nat.add_assoc,Nat.add_comm 1]),place_cons,
      place_left ε (speed_pos he hR) hp]
    rfl

theorem kernel_node (h : Envelope D) (he : 0 < ε) (hR : 0 ≤ R)
    (hu : Inside R u) (hv : Inside R v) (m n : ℕ) :
    kernel D ε R u v (node m) (node n) =
      osEntry D (rightWord ε (speed ε R) m 0 u) (rightWord ε (speed ε R) n 0 v) := by
  rw [kernel,sample_entry h he hR hu hv _ _ _ 0 (Nat.add_zero _).symm,place_right]

theorem entry_boundary (h : Ordered.Regular D) (hR : 0 ≤ R) (u v : Word) (p : ℕ) :
    Tendsto (fun ε => entry (displaced D ε R p
      (conj (endpoint (speed ε R))) (endpoint (speed ε R))) u v)
      (𝓝[>] 0) (𝓝 (entry D.moment u v)) := by
  induction u generalizing v with
  | nil =>
    have ht := (h.boundary (fun i => (v.get i).1) (fun i => (v.get i).2)).2
    simp only [Prod.mk.eta,List.ofFn_get] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (amplitude_end D _ _ he hR p).symm
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [entry]
    exact tendsto_finsetSum _ fun i _ => (ih ((i,mirror f)::v)).const_mul _

end ChargeLimit.Reflection
