import ChargeLimit.TreeHaarCount
import ChargeLimit.TreeHaarWalk

/-! The remaining gauge-fixed links are independent Haar coordinates, jointly with the original two-link products. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

def chart (N : ℕ+) : Haar.Chart (Free N) (Edge (N*2)) where
  slot := slot N
  L U e := lift U e.val.1
  R U e := (lift U (e.val.1 + unitStep e.val.2))⁻¹
  left_cont := continuous_pi fun _ => walk_cont _ _
  right_cont := continuous_pi fun _ => (walk_cont _ _).inv
  fixed h := by
    have he := lift_eq (fun p => h _ (branch_away p))
    rw [he]
    exact ⟨rfl,rfl⟩

def read (U : GaugeField (N*2)) : Links (Free N) := fun e => reduce U e.val

lemma read_eq (N : ℕ+) : (chart N).read = read := rfl

lemma read_cont (N : ℕ+) : Continuous (read (N:=N)) := (chart N).read_cont

theorem read_law (N : ℕ+) :
    MeasurePreserving (read (N:=N)) (gaugeMeasure (N*2)) (law (Free N)) :=
  (chart N).read_law

lemma keep (U : GaugeField (N*2)) (F : Links (Free N)) :
    fermionLinks ((chart N).fill U F) = fermionLinks U := by
  funext ⟨x,i⟩
  change (chart N).fill U F (fineSite x,i) * (chart N).fill U F (Haar.straight N (x,i)) = _
  rw [(chart N).away _ _ _ (base_away _ _),(chart N).away _ _ _ (straight_away _)]
  rfl

theorem joint (N : ℕ+) :
    MeasurePreserving (fun U => (fermionLinks U,read (N:=N) U))
      (gaugeMeasure (N*2)) ((gaugeMeasure N).prod (law (Free N))) :=
  (chart N).joint (Haar.coarse_law N) keep

end ChargeLimit.TreeHaar
