import ChargeLimit.FiniteMean

/-! A linear functional extracted from the ordered table.
Existence on all families is a harmless linear extension.
Only its unique restriction to bounded-length words is used. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Ordered
open Physical Moment

def Reads (D : Data) (n : ℕ) (M : Functional) : Prop :=
  ∀ {k : ℕ}, k ≤ n → ∀ u : Input k,
    u.Reconstruction D (M (fun R => product R u.word))

variable {M N : Functional} {D E : Data} {n : ℕ}

theorem Reads.transfer (h : Reads D n M)
    (he : ∀ {k}, k ≤ n → ∀ u : Input k, u.grid E = u.grid D) : Reads E n M :=
  fun {_} hk u => (h hk u).congr (he hk u)

theorem Reads.unique (h : Reads D n M) (g : Reads D n N)
    {A : Moment.Family} (ha : A ∈ words n) : M A = N A := by
  induction ha using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨w,hc,hl,rfl⟩ := ha
    have he := (h hl (Input.ofWord hc)).eq.symm.trans (g hl (Input.ofWord hc)).eq
    rw [Input.ofWord_word] at he
    exact he
  | zero => simp
  | add _ _ _ _ ih ik => rw [map_add,map_add,ih,ik]
  | smul z _ _ ih => rw [map_smul,map_smul,ih]

lemma sector_reads {T : QuantumTheory} (W : IsWightman T) (n : ℕ) :
    Reads (sector T) n (value T) :=
  fun {_} _ u => u.reconstruction W

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def Controlled (P : Measure S) (T : S → QuantumTheory) (n : ℕ) : Prop :=
  ∀ {k}, k ≤ n → ∀ u : Input k, u.Control P T

lemma FiniteSectors.controlled [IsFiniteMeasure P] (hf : FiniteSectors P T)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (n : ℕ) : Controlled P T n :=
  fun {_} _ => hf.control hw

variable (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (ha : ∀ {k}, k ≤ n → Averages P T D k) (hc : Controlled P T n)
include hw ha hc

theorem controlled_raw : Raw P T n := by
  intro w h hl
  have he := ((Input.ofWord h).mean_reconstruction hw (ha hl) (hc hl _)).1
  simpa only [Input.moment,Input.ofWord_word] using he

theorem reads_iff : Reads D n M ↔ Moment.Represents P T n M := by
  have hr := controlled_raw hw ha hc
  constructor
  · intro h
    apply (Moment.represents_iff hr).mpr
    intro w hh hl
    let u := Input.ofWord hh
    have he := (h hl u).eq.symm.trans (u.mean_reconstruction hw (ha hl) (hc hl u)).2.eq
    simpa only [u,Input.ofWord_word,Input.moment] using he
  · intro h k hk u
    rw [h.average (Moment.word u.compact_word (by rwa [Input.length]))]
    exact (u.mean_reconstruction hw (ha hk) (hc hk u)).2

end ChargeLimit.Ordered
