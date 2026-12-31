import ChargeLimit.Dilation
import ChargeLimit.Diagonal
import Mathlib.Tactic.Abel

/-!
Uniform passage through an arbitrary fixed number of unbounded insertions.
A one-field energy estimate suffices. On the graph topology of all
field words we will also prove the needed property directly from weak
temperedness. The vector to the right may depend on R.
-/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- For example, graph seminorms of powers of 1 + H or of arbitrary words.
The Hilbert norm on the domain need not be complete. -/
structure Scale (D : Type*) [NormedAddCommGroup D] [NormedSpace ℂ D] where
  Index : Type
  q : Index → Seminorm ℂ D
  root : Index
  base : ∀ u, ‖u‖ ≤ q root u

def cost (s : Finset (ℕ × ℕ)) (f : Test) : ℝ := ∑ m ∈ s, jet m.1 m.2 f

theorem cost_nonneg (s : Finset (ℕ × ℕ)) (f : Test) : 0 ≤ cost s f :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma TestGrowth.cost {f : ℕ → Test} (hf : TestGrowth f) (s : Finset (ℕ × ℕ)) :
    Growth fun n => ChargeLimit.cost s (f n) :=
  Growth.sum s (f := fun m n => jet m.1 m.2 (f n)) fun _ _ => hf _ _

lemma TestRapid.cost {f : ℕ → Test} (hf : TestRapid f) (s : Finset (ℕ × ℕ)) :
    Rapid fun n => ChargeLimit.cost s (f n) :=
  Rapid.sum s (f := fun m n => jet m.1 m.2 (f n)) fun _ _ => hf _ _

namespace Scale
variable (E : Scale D)

/-- A standard energy bound with finitely many Schwartz seminorms. -/
def BoundedField (F : Test → Module.End ℂ D) : Prop :=
  ∀ k, ∃ (l : E.Index) (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ f u, E.q k (F f u) ≤ C * cost s f * E.q l u

def Moderate (u : ℕ → D) : Prop := ∀ k, Growth fun n => E.q k (u n)

/-- A finite sum of rapid scalar weights times moderate vectors. The
scalar is common to all graph seminorms of its term. -/
inductive Small : (ℕ → D) → Prop where
  | weighted {u : ℕ → D} {b : ℕ → ℝ} (hr : Rapid b) (hb : ∀ n, 0 ≤ b n)
      (hm : E.Moderate u) : Small (fun n => (b n:ℂ) • u n)
  | add {u v : ℕ → D} (h : Small u) (k : Small v) : Small (fun n => u n + v n)

def TameField (F : Test → Module.End ℂ D) : Prop :=
  ∀ (f : ℕ → Test) (u : ℕ → D), TestGrowth f → E.Moderate u →
    E.Moderate fun n => F (f n) (u n)

/-- B acts like A up to rapid errors, even on polynomially growing vectors.
Pairs compose in the order of the original fields. -/
def Acts (A B : ℕ → Module.End ℂ D) : Prop :=
  ∀ u v : ℕ → D, E.Moderate u → E.Small (fun n => v n - u n) →
    E.Moderate (fun n => A n (u n)) ∧ E.Small (fun n => B n (v n) - A n (u n))

lemma const (x : D) : E.Moderate (fun _ => x) := fun _ => Growth.const _

lemma zero : E.Small (fun _ => 0) := by
  simpa using (Small.weighted Rapid.zero (fun _ => le_rfl) (E.const 0))

variable {E} {u v : ℕ → D} {A B A' B' : ℕ → Module.End ℂ D}

lemma Moderate.add (hu : E.Moderate u) (hv : E.Moderate v) :
    E.Moderate fun n => u n + v n :=
  fun k => ((hu k).add (hv k)).mono fun _ => map_add_le_add _ _ _

lemma Moderate.smul (hu : E.Moderate u) (z : ℂ) : E.Moderate fun n => z • u n := by
  intro k
  simp only [map_smul_eq_mul]
  exact (Growth.const ‖z‖).mul (hu k) fun _ => apply_nonneg _ _

lemma Small.smul (hu : E.Small u) (z : ℂ) : E.Small fun n => z • u n := by
  induction hu with
  | weighted hr hb hm =>
    simpa only [smul_comm z] using Small.weighted hr hb (hm.smul z)
  | add _ _ ih ik =>
    simpa only [smul_add] using ih.add ik

lemma Small.sub (hu : E.Small u) (hv : E.Small v) :
    E.Small fun n => u n - v n := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

lemma Small.rapid (hu : E.Small u) (k : E.Index) : Rapid fun n => E.q k (u n) := by
  induction hu with
  | weighted hr hb hm =>
    simp only [map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb _)]
    exact hr.mul_growth hb (hm k)
  | add _ _ ih ik =>
    exact (ih.add ik).mono fun _ => map_add_le_add _ _ _

lemma Small.norm (hu : E.Small u) : Rapid (fun n => ‖u n‖) :=
  (hu.rapid E.root).mono fun n => E.base (u n)

lemma Small.tendsto (hu : E.Small u) : Tendsto u atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (hu.norm.vanish fun _ => norm_nonneg _)

lemma Small.near_const {x : D} (h : E.Small fun n => u n - x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨C,hC,hb⟩ := h.norm.bounded
  exact ⟨C+‖x‖,by positivity,fun n => by linarith [norm_sub_norm_le (u n) x, hb n]⟩

lemma Acts.on_const (h : E.Acts A B) (x : D) :
    E.Small fun n => B n x - A n x :=
  (h _ _ (E.const x) (show E.Small (fun _ => x - x) by simpa using E.zero)).2

lemma Acts.id (E : Scale D) : E.Acts (fun _ => 1) (fun _ => 1) := fun _ _ hu hv => ⟨hu,hv⟩

lemma Acts.zero (E : Scale D) : E.Acts (fun _ => 0) (fun _ => 0) := by
  intro u v _ _
  simpa using And.intro (E.const 0) E.zero

lemma Acts.mul (h : E.Acts A B) (g : E.Acts A' B') :
    E.Acts (fun n => A n * A' n) (fun n => B n * B' n) := by
  intro u v hu hv
  obtain ⟨hw, hz⟩ := g _ _ hu hv
  exact h _ _ hw hz

lemma Acts.smul (h : E.Acts A B) (z : ℂ) :
    E.Acts (fun n => z • A n) (fun n => z • B n) := by
  intro u v hu hv
  obtain ⟨hw, hz⟩ := h _ _ hu hv
  exact ⟨hw.smul z, by simpa only [LinearMap.smul_apply, smul_sub] using hz.smul z⟩

lemma Acts.add (h : E.Acts A B) (g : E.Acts A' B') :
    E.Acts (fun n => A n + A' n) (fun n => B n + B' n) := by
  intro u v hu hv
  obtain ⟨hw,hz⟩ := h _ _ hu hv
  obtain ⟨hw',hz'⟩ := g _ _ hu hv
  refine ⟨hw.add hw', ?_⟩
  have he (n : ℕ) :
      B n (v n) - A n (u n) + (B' n (v n) - A' n (u n)) =
      (B n + B' n) (v n) - (A n + A' n) (u n) := by
    simp only [LinearMap.add_apply]
    abel
  simpa only [he] using hz.add hz'

lemma Acts.sum {ι : Type*} (s : Finset ι) {F G : ι → ℕ → Module.End ℂ D}
    (h : ∀ i ∈ s, E.Acts (F i) (G i)) :
    E.Acts (fun n => ∑ i ∈ s, F i n) (fun n => ∑ i ∈ s, G i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Acts.zero E
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

variable {F : Test → Module.End ℂ D} {f g : ℕ → Test}

lemma BoundedField.tame (h : E.BoundedField F) : E.TameField F := by
  intro f u hf hu k
  obtain ⟨l,s,C,_,he⟩ := h k
  exact (((Growth.const C).mul (hf.cost s) (fun _ => cost_nonneg ..)).mul
    (hu l) (fun _ => apply_nonneg _ _)).mono (fun n => he _ _)

lemma TameField.small_right (h : E.TameField F) (hf : TestGrowth f)
    (hu : E.Small u) : E.Small fun n => F (f n) (u n) := by
  induction hu with
  | weighted hr hb hm =>
    simpa only [map_smul] using Small.weighted hr hb (h _ _ hf hm)
  | add _ _ ih ik =>
    simpa only [map_add] using ih.add ik

lemma TameField.small_left (h : E.TameField F)
    (hs : ∀ (z : ℂ) f u, F (z • f) u = z • F f u)
    (hf : TestRapid f) (hu : E.Moderate u) :
    E.Small fun n => F (f n) (u n) := by
  obtain ⟨b,hb,hr,he⟩ := Rapid.diagonal (u:=fun i j n => jet i j (f n)) hf
  let g (n : ℕ) := ((b n:ℂ)⁻¹) • f n
  have hg : TestGrowth g := by
    intro i j
    simp only [g,map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hb _)]
    exact he i j
  have ht (n : ℕ) : (b n:ℂ) • F (g n) (u n) = F (f n) (u n) := by
    rw [← hs]
    have hn : (b n:ℂ) ≠ 0 := by exact_mod_cast (hb n).ne'
    simp [g,smul_inv_smul₀ hn]
  simpa only [ht] using Small.weighted hr (fun n => (hb n).le) (h _ _ hg hu)

lemma TameField.same (h : E.TameField F) (hf : TestGrowth f) :
    E.Acts (fun n => F (f n)) (fun n => F (f n)) := by
  intro u v hu hv
  exact ⟨h _ _ hf hu,by simpa only [map_sub] using h.small_right hf hv⟩

lemma TameField.change (h : E.TameField F)
    (hz : ∀ (z : ℂ) f u, F (z • f) u = z • F f u)
    (hs : ∀ f g u, F (f-g) u = F f u - F g u)
    (hf : TestGrowth f) (hg : TestGrowth g) (hd : TestRapid fun n => g n - f n) :
    E.Acts (fun n => F (f n)) (fun n => F (g n)) := by
  intro u v hu hv
  refine ⟨h _ _ hf hu, ?_⟩
  simpa only [map_sub, hs, sub_add_sub_cancel] using
    (h.small_right hg hv).add (h.small_left hz hd hu)

lemma TameField.cut (h : E.TameField F)
    (hz : ∀ (z : ℂ) f u, F (z • f) u = z • F f u)
    (hs : ∀ f g u, F (f-g) u = F f u - F g u) (f : Test) :
    E.Acts (fun _ => F f) (fun n => F (ChargeLimit.cut n f)) :=
  h.change hz hs (TestGrowth.const f) (TestGrowth.cut f) (TestRapid.cut f)

end Scale
end ChargeLimit
