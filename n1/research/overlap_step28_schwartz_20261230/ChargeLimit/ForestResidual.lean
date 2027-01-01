import ChargeLimit.ForestPair

/-! A local nonlinear estimate for every gauge-fixed link relative to the prescribed data. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

def reference (V : Links N G) (x : Lattice N) (b : Bit) (i : Fin 4) :=
  if b i then V (x,i) else 1

def residual (L : G → ℝ) (U : Links (N*2) G) (x : Lattice N) (b : Bit) (i : Fin 4) :=
  L (U (node x b,i) * (reference (coarse U) x b i)⁻¹)

lemma Length.higher (h : Length L) (hf : Fixed U) (x : Lattice N)
    (hb : Branch b j) (hij : i < j) :
    residual L U x (hi b j) i ≤ residual L U x b i + price L U x i j := by
  have he : U (node x b + unitStep i,j) = 1 := by
    cases ht : b i with
    | false => rw [Whitney.step_lo x ht]; exact hf _ _ _ (hb.higher hij)
    | true => rw [Whitney.step_hi x ht]; exact hf _ _ _ (hb.lower i)
  rw [residual,residual,← Whitney.step_lo x hb.low,reference,hi_ne hij.ne,← reference]
  refine (h.step _ _ _).trans (add_le_add le_rfl ?_)
  rw [ordered i j (hf x _ _ hb) he]
  exact one_price L U x b i j

lemma Length.frontier (h : Length L) (hf : Fixed U) (x : Lattice N)
    (hb : Branch b i) :
    residual L U x (hi b i) i ≤ travel L U x i b := by
  have he := h.pair_bound hf x hb.low
  rw [pair,hf x _ _ hb,one_mul,Whitney.step_lo x hb.low] at he
  rwa [residual,reference,hi_self,if_pos rfl]

lemma Length.branch (h : Length L) (hf : Fixed U) (x : Lattice N)
    (hb : Branch b i) : residual L U x b i = 0 := by
  simp [residual,reference,hb.low,hf x b i hb,h.unit]

lemma Length.diag (h : Length L) (U : Links (N*2) G) (x : Lattice N) (i : Fin 4) :
    price L U x i i = 0 := by
  simp [price,cell,loop,h.unit]

lemma Length.skip (h : Length L) (U : Links (N*2) G) (x : Lattice N) (b : Bit) (i : Fin 4) :
    travel L U x i (lo b i) = travel L U x i b := by
  cases he : b i with
  | false => rw [Whitney.lo_eq he]
  | true => simpa only [h.diag,add_zero] using extend L U x i he

end ChargeLimit.Forest
