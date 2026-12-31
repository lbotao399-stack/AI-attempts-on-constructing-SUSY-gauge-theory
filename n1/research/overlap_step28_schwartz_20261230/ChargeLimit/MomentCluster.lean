import ChargeLimit.SectorCluster

/-! Translate the second block of a word. Every component uses
exactly the same averaging test, independent of the component. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace ChargeLimit.Ordered
open Physical Cells GNS Spectral

def joined (a : X) (u v : Word) := u ++ shiftWord a v

def spread (m : Word → ℂ) (u v : Word) (n : ℕ) (x : X) :=
  tile standard x * m (joined (Rep.wide n x) u v)

def clusterValue (m : Word → ℂ) (u v : Word) (n : ℕ) : ℂ :=
  ∫ x, spread m u v n x

variable {T : QuantumTheory} (W : SectorBase T)

def bra (u : Word) : T.H →L[ℂ] ℂ :=
  innerSL ℂ (reverseProduct T u (vacuum (kinBase W)):T.H)

lemma bra_word (u v : Word) :
    bra W u (vec (kinBase W) v) = vacuumNumber (kinBase W) (u ++ v) := by
  rw [vacuumNumber,vec,vec,product_append]
  exact product_adj (kinBase W) u _ _

lemma bra_one (u : Word) : bra W u T.vacuum = vacuumNumber (kinBase W) u := by
  have hb := bra_word W u []
  rw [List.append_nil] at hb
  exact hb

lemma bra_joined (u v : Word) (a : X) :
    bra W u ((translations W).U a (vec (kinBase W) v)) =
      vacuumNumber (kinBase W) (joined a u v) := by
  have he := Realization.move (kinBase W) a 1 (ket v)
  rw [motion_shift,Realization.evaluation_ket,Realization.evaluation_ket] at he
  unfold joined
  rw [← bra_word,he]
  rfl

lemma spread_eq (u v : Word) (n : ℕ) :
    spread (vacuumNumber (kinBase W)) u v n =
      (fun x => bra W u (tile standard x • ((translations W).widen n).U x (vec (kinBase W) v))) := by
  funext x
  rw [map_smul,smul_eq_mul,spread,← bra_joined]
  rfl

lemma cluster_eq (u v : Word) (n : ℕ) :
    clusterValue (vacuumNumber (kinBase W)) u v n =
      bra W u ((translations W).average (tile standard) n (vec (kinBase W) v)) := by
  rw [clusterValue,spread_eq]
  exact (bra W u).integral_comp_comm (((translations W).widen n).integrable _ _)

variable {E : Data}

theorem BasicData.spread_integrable (h : BasicData E) (u v : Word) (n : ℕ) :
    Integrable (spread E.moment u v n) := by
  let V := h.baseModel
  rw [← h.number (kinBase V),spread_eq]
  exact (bra V u).integrable_comp (((translations V).widen n).integrable _ _)

theorem BasicData.cluster (h : BasicData E) (u v : Word) :
    Tendsto (clusterValue E.moment u v) atTop (𝓝 (E.moment u * E.moment v)) := by
  let V := h.baseModel
  have hg := h.numbers.ergodic
  rw [← h.number (kinBase V)] at hg ⊢
  have he := ((bra V u).continuous.tendsto _).comp
    (Realization.average_word V hg (tile_integral standard) v)
  rw [map_smul,bra_one,smul_eq_mul,mul_comm] at he
  exact he.congr' (Eventually.of_forall fun n => (cluster_eq V u v n).symm)

end ChargeLimit.Ordered
