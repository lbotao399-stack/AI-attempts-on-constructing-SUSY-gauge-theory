import ChargeLimit.HeatDetermination
import ChargeLimit.CountedEnvelope

/-! A sufficient ordered input using only strictly separated compact
one-letter tests. Each comparison is with the spatially smeared
forms at one positive split chosen for this product. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

open Reconstruction
variable {D : Data} {A : Rows K} {V : Ends K}

def Reads (D : Data) (A : Rows K) (V : Ends K) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field) (f : Fin k → Test), Mask f →
    ∃ e, Apart e f ∧ D.get l (packetTest f) = ∫ t, A.clockRead V e l f t

namespace Reads
variable [CompleteSpace E]

theorem agrees (h : Reads D A V) (hv : V.Fixed) (hd : LocalLinear D) (k : ℕ) :
    Agrees D (A.data V) k := by
  intro l
  have he : BoxReads D (A.data V) l := by
    intro f hf
    obtain ⟨e,ha,hr⟩ := h l f hf
    exact hr.trans (A.clock_integral hv l hf.1 ha).2.symm
  exact he.all hd (A.localLinear V)

theorem table (h : Reads D A V) (hv : V.Fixed) (hd : LocalLinear D) : Table D := by
  intro k l
  obtain ⟨N,C,hb⟩ := A.kernel_bound V l
  exact ⟨_,N,C,hb,h.agrees hv hd k l⟩

theorem envelope (h : Reads D A V) (hv : V.Fixed) (hd : LocalLinear D) : Envelope D :=
  Table.envelope (h.table hv hd)

theorem identifies (h : Reads D A V) (hv : V.Fixed) (hd : LocalLinear D)
    {k : ℕ} (l : Fin k → Paper.Field) : EqOn (D.extension l) (A.kernel V l) (tube k) :=
  (show Provides D l (A.kernel V l) from
    ⟨(A.provides V l).1,h.agrees hv hd k l⟩).eq

theorem sampled {L : Regulators} (h : Reads L.table A V) (hv : V.Fixed)
    (hc : L.Converges) (P : ∀ k, Patch k) : Sampled P L :=
  (sampled_iff P).mpr ⟨hc,h.envelope hv hc.localLinear⟩

end Reads

theorem reads_iff [CompleteSpace E] (hv : V.Fixed) (hd : LocalLinear D) :
    Reads D A V ↔ ∀ k, Agrees D (A.data V) k := by
  refine ⟨fun h => h.agrees hv hd,fun h k l f hf => ?_⟩
  obtain ⟨e,he⟩ := hf.2
  exact ⟨e,he,(h k l _ hf.ordered).trans (A.clock_integral hv l hf.1 he).2⟩

end ChargeLimit.Heat
