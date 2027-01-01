import ChargeLimit.TreeHaarUndo

/-! Exact product Haar change of coordinates, including all nonroot gauge variables. -/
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

def start (G : Links (Child N)) : GaugeField (N*2) := fun e => (extend G e.1)⁻¹
def finish (G : Links (Child N)) : GaugeField (N*2) := fun e => extend G (e.1 + unitStep e.2)

lemma start_cont (N : ℕ+) : Continuous (start (N:=N)) :=
  continuous_pi fun e => ((continuous_apply e.1).comp (extend_cont N)).inv

lemma finish_cont (N : ℕ+) : Continuous (finish (N:=N)) :=
  continuous_pi fun e => (continuous_apply (e.1+unitStep e.2)).comp (extend_cont N)

lemma undo_mul (G : Links (Child N)) (U : GaugeField (N*2)) :
    undo G U = start G * U * finish G := by
  funext e
  simp only [undo,gaugeTransform,Pi.inv_apply,inv_inv,Pi.mul_apply,start,finish]

lemma dec_cont (N : ℕ+) : Continuous (decode (N:=N)) := by
  change Continuous (fun d : Data N => decode d)
  simp only [decode,undo_mul]
  exact (((start_cont N).comp continuous_snd).mul
    ((fill_cont N).comp continuous_fst)).mul ((finish_cont N).comp continuous_snd)

def coordinates (N : ℕ+) : GaugeField (N*2) ≃ₜ Data N where
  toFun := encode
  invFun := decode
  left_inv := left
  right_inv := right
  continuous_toFun := enc_cont N
  continuous_invFun := dec_cont N

abbrev productLaw (N : ℕ+) :=
  ((gaugeMeasure N).prod (law (Free N))).prod (law (Child N))

lemma random (N : ℕ+) :
    MeasurePreserving (fun z : GaugeField (N*2) × Links (Child N) => undo z.2 z.1)
      ((gaugeMeasure (N*2)).prod (law (Child N))) (gaugeMeasure (N*2)) := by
  have h := Haar.shear start finish (start_cont N) (finish_cont N)
  simp only [undo_mul]
  exact measurePreserving_snd.comp (h.comp Measure.measurePreserving_swap)

theorem encode_law (N : ℕ+) :
    MeasurePreserving (encode (N:=N)) (gaugeMeasure (N*2)) (productLaw N) := by
  have h := Haar.shear frame (fun _ => (1 : Links (Child N))) (frame_cont N) continuous_const
  simp only [mul_one] at h
  refine Haar.descent (random N) (enc_cont N).measurable ?_
  simp only [Function.comp_def,encode,coarse_undo,read_undo,frame_undo]
  exact ((joint N).prod (MeasurePreserving.id _)).comp h

theorem decode_law (N : ℕ+) :
    MeasurePreserving (decode (N:=N)) (productLaw N) (gaugeMeasure (N*2)) := by
  refine Haar.descent (encode_law N) (dec_cont N).measurable ?_
  rw [Function.LeftInverse.comp_eq_id (show Function.LeftInverse (decode (N:=N)) encode from left)]
  exact MeasurePreserving.id _

end ChargeLimit.TreeHaar
