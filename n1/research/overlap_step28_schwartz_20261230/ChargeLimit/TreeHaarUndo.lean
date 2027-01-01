import ChargeLimit.TreeHaarCondition
import ChargeLimit.TreeHaarVertex

/-! Recover all original fine links from the coarse field, 45 free links and 15 relative vertex values. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {F : Links (Free N)}

variable {G : Links (Child N)}

def undo (G : Links (Child N)) (U : GaugeField (N*2)) :=
  gaugeTransform (extend G)⁻¹ U

lemma undo_eq (G : Links (Child N)) (U : GaugeField (N*2)) :
    undo G U = Forest.gauge (extend G)⁻¹ U := rfl

theorem frame_undo (G : Links (Child N)) (U : GaugeField (N*2)) :
    frame (undo G U) = frame U * G := by
  have he := Forest.lift_gauge (anchored G).inv U
  rw [← undo_eq,mul_inv_eq_iff_eq_mul] at he
  unfold frame
  rw [he]
  change vertex (lift U) * vertex (extend G) = _
  rw [vertex_extend]

theorem read_undo (G : Links (Child N)) (U : GaugeField (N*2)) :
    read (undo G U) = read U := by
  funext e
  rw [read,read,undo_eq,Forest.invariant (anchored G).inv]

theorem coarse_undo (G : Links (Child N)) (U : GaugeField (N*2)) :
    fermionLinks (undo G U) = fermionLinks U := (anchored G).inv.keep U

theorem undo_frame (U : GaugeField (N*2)) : undo (frame U) (reduce U) = U := by
  rw [undo_eq,frame,extend_vertex (Forest.anchor U),Forest.reduce,
    Forest.gauge_mul,inv_mul_cancel,Forest.gauge_one]

abbrev Data (N : ℕ+) := (GaugeField N × Links (Free N)) × Links (Child N)
def encode (U : GaugeField (N*2)) : Data N := ((fermionLinks U,read U),frame U)
def decode (d : Data N) := undo d.2 (fill d.1.1 d.1.2)

theorem left (U : GaugeField (N*2)) : decode (encode U) = U := by
  simp only [decode,encode,fill_read,undo_frame]

theorem right (d : Data N) : encode (decode d) = d := by
  simp only [decode,encode,frame_undo,read_undo,coarse_undo,product,read_fill,
    frame_fixed (fixed _ _),one_mul]

lemma enc_cont (N : ℕ+) : Continuous (encode (N:=N)) :=
  (links_continuous.prodMk (read_cont N)).prodMk (frame_cont N)

end ChargeLimit.TreeHaar
