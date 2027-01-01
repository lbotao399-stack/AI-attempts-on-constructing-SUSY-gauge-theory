import ChargeLimit.TreeHaarChart
import ChargeLimit.TreeHaarFill
import ChargeLimit.PushLaw

/-! The tree gauge section at every fixed V, with no almost-everywhere exception in the coarse data. -/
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

theorem read_fill (V : GaugeField N) (F : Links (Free N)) : read (fill V F) = F := by
  funext e
  rw [read,(fixed V F).reduce_eq]
  exact free V F e

theorem fill_read (U : GaugeField (N*2)) :
    fill (fermionLinks U) (read U) = reduce U := by
  refine determine (fixed _ _) (Forest.fixed _) ?_ (fun e => free _ _ e)
  rw [product]
  exact (Forest.preserve U).symm

lemma straight_away_tree (p : Child N) : branch N p ∉ range (Haar.straight N) := by
  rintro ⟨e,h⟩
  exact separate e ⟨p,h.symm⟩

lemma straight_away_free (e : Free N) : slot N e ∉ range (Haar.straight N) := by
  rintro ⟨p,h⟩
  exact straight_away p ⟨e,h.symm⟩

theorem lift_preserved (U : GaugeField (N*2)) (V : GaugeField N) :
    lift (Push.fill true U V) = lift U :=
  lift_eq fun p => (Haar.coarse N).away U V _ (straight_away_tree p)

theorem read_preserved (U : GaugeField (N*2)) (V : GaugeField N) :
    read (Push.fill true U V) = read U := by
  funext e
  have h : Push.fill true U V e.val = U e.val :=
    (Haar.coarse N).away U V _ (straight_away_free e)
  simp only [read,reduced,lift_preserved,h]

theorem conditional (U : GaugeField (N*2)) (V : GaugeField N) :
    reduce (Push.fill true U V) = fill V (read U) := by
  rw [← fill_read,Push.links,read_preserved]

lemma section_cont (V : GaugeField N) : Continuous (fill V) :=
  (fill_cont N).comp (continuous_const.prodMk continuous_id)

end ChargeLimit.TreeHaar
