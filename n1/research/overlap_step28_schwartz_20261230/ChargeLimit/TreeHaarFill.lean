import ChargeLimit.TreeHaarCount
import ChargeLimit.TreeHaarWalk

/-! Exact parameterization of the full tree slice at each prescribed coarse field. -/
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

def fill (V : GaugeField N) (F : Links (Free N)) : GaugeField (N*2) :=
  Haar.put (Haar.straight N) (Haar.put (slot N) 1 F) V

lemma fill_cont (N : ℕ+) :
    Continuous (fun z : GaugeField N × Links (Free N) => fill z.1 z.2) := by
  exact (Haar.put_continuous (Haar.straight N)).comp
    (((Haar.put_continuous (slot N)).comp
      (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)

lemma branch_fill (V : GaugeField N) (F : Links (Free N)) (p : Child N) :
    fill V F (branch N p) = 1 := by
  have he : branch N p ∉ range (Haar.straight N) := by
    rintro ⟨e,h⟩
    exact separate e ⟨p,h.symm⟩
  rw [fill,Haar.put_away _ _ _ he,Haar.put_away _ _ _ (branch_away p)]
  rfl

theorem fixed (V : GaugeField N) (F : Links (Free N)) : Fixed (fill V F) :=
  fixed_iff.mpr (branch_fill V F)

lemma first_one (h : Fixed U) (x : Lattice N) (i : Fin 4) :
    U (fineSite x,i) = 1 := by
  obtain ⟨p,hp⟩ := first x i
  rw [← hp,fixed_iff.mp h]

lemma last_eq (h : Fixed U) (e : Edge N) :
    U (Haar.straight N e) = fermionLinks U e := by
  rw [fermionLinks,first_one h,one_mul]
  rfl

lemma last (V : GaugeField N) (F : Links (Free N)) (e : Edge N) :
    fill V F (Haar.straight N e) = V e :=
  Haar.put_at _ _ _ _

theorem product (V : GaugeField N) (F : Links (Free N)) :
    fermionLinks (fill V F) = V := by
  funext e
  rw [← last_eq (fixed V F),last]

lemma free (V : GaugeField N) (F : Links (Free N)) (e : Free N) :
    fill V F (slot N e) = F e := by
  have he : slot N e ∉ range (Haar.straight N) := by
    rintro ⟨d,hd⟩
    exact straight_away d ⟨e,hd.symm⟩
  rw [fill,Haar.put_away _ _ _ he,Haar.put_at]

lemma determine (h : Fixed U) (k : Fixed W) (hp : fermionLinks U = fermionLinks W)
    (he : ∀ e, U (slot N e) = W (slot N e)) : U = W := by
  funext d
  rcases cases_edge d with ⟨p,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · rw [fixed_iff.mp h,fixed_iff.mp k]
  · rw [last_eq h,last_eq k,hp]
  exact he e

end ChargeLimit.TreeHaar
