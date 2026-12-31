import ChargeLimit.OrderedProbe
import ChargeLimit.MomentAverage

/-! The ordered tests determine individual vacuum moments. All nested
limits in this statement are witnessed by convergence proofs. There
is no assertion of uniform conditioning in the boundary parameter. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.Ordered
open Physical

structure Data where
  get : {k : ℕ} → (Fin k → Paper.Field) → 𝓢(Points k,ℂ) → ℂ

def sector (T : QuantumTheory) : Data where
  get l f := T.schwinger l f

def Agrees (D E : Data) (k : ℕ) : Prop :=
  ∀ (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)), TimeOrdered f → D.get l f = E.get l f

lemma node_tendsto : Tendsto node atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within node
  · unfold node
    simpa [Function.comp_def] using!
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp (tendsto_add_atTop_nat 1)
  · exact Eventually.of_forall node_pos

namespace Input
variable {k : ℕ} (u : Input k) {T : QuantumTheory} {D E : Data}

def word : Word := List.ofFn fun i => (u.labels i,u.tests i)
@[simp] lemma length : u.word.length = k := List.length_ofFn
lemma compact_word : CompactWord u.word := by
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact u.compact i

def moment (T : QuantumTheory) : ℂ := Moment.value T (fun R => product R u.word)

lemma moment_eq (V : Kinematics T) :
    u.moment T = ⟪T.vacuum,(T.word u.word (vacuum V):T.H)⟫_ℂ := by
  rw [moment,Moment.value_eq V,product_word]

def grid (D : Data) (m n : ℕ) := D.get u.labels (u.probe m n)
def interior (D : Data) (m : ℕ) := read (u.grid D m) (endpoint (u.scale m))
def evaluate (D : Data) := limUnder atTop (u.interior D)

structure Reconstruction (D : Data) (a : ℂ) : Prop where
  converges : ∀ m, Recovers (u.grid D m) (endpoint (u.scale m)) (u.interior D m)
  boundary : Tendsto (u.interior D) atTop (𝓝 a)

lemma Reconstruction.eq {u : Input k} {a : ℂ} (h : u.Reconstruction D a) : u.evaluate D = a :=
  h.boundary.limUnder_eq

theorem grid_agrees (h : Agrees D E k) : u.grid D = u.grid E := by
  funext m n
  exact h _ _ (u.ordered m n)

lemma Reconstruction.congr {u : Input k} {a : ℂ} (h : u.Reconstruction D a)
    (he : u.grid E = u.grid D) : u.Reconstruction E a := by
  have hi : u.interior E = u.interior D := by unfold interior; rw [he]
  exact ⟨by rw [hi,he]; exact h.converges,by rw [hi]; exact h.boundary⟩

def shiftedIntegral (T : QuantumTheory) (m : ℕ) : ℂ :=
  ∫ x, packet u.tests x * T.continued u.labels (shifted (node m) x)

lemma shifted_read (W : IsWightman T) (m : ℕ) :
    Recovers (u.grid (sector T) m) (endpoint (u.scale m)) (u.shiftedIntegral T m) := by
  have he : u.grid (sector T) m = fun n =>
      deform (T.continued u.labels) (packet u.tests) (node m) u.radius (node n) :=
    funext fun n => u.sample T m n
  rw [he]
  exact read_deform (W.analytic u.labels) (packet_smooth u.tests).continuous
    (packet_compact u.compact) (node_pos m) u.size

lemma shifted_limit (W : IsWightman T) :
    Tendsto (u.shiftedIntegral T) atTop (𝓝 (u.moment T)) := by
  rw [u.moment_eq (kin W)]
  exact (W.boundary u.labels u.tests).2.comp node_tendsto

theorem reconstruction (W : IsWightman T) :
    u.Reconstruction (sector T) (u.moment T) := by
  have he : u.interior (sector T) = u.shiftedIntegral T :=
    funext fun m => (u.shifted_read W m).eq
  exact ⟨fun m => by rw [he]; exact u.shifted_read W m,by rw [he]; exact u.shifted_limit W⟩

def ofWord {w : Word} (hc : CompactWord w) : Input w.length where
  labels i := (w.get i).1
  tests i := (w.get i).2
  compact i := hc _ (List.get_mem w i)

@[simp] lemma ofWord_word {w : Word} (hc : CompactWord w) : (ofWord hc).word = w := by
  simp [word,ofWord]

end Input
end ChargeLimit.Ordered
