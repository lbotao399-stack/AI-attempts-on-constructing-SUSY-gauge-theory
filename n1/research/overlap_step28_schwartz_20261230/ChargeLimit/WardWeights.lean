import ChargeLimit.WardTable

/-! Ordered limits of arbitrary finite readings, including one
auxiliary insertion with its own cutoff-dependent normalization.
No common set of local field labels is required. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {j : Fin (k+1)}

abbrev Weights (N : ℕ+) (k : ℕ) := (Fin k → Lattice N) → ℂ

def weigh (a : ℝ) (p : Weights N k) : 𝓢(Points k,ℂ) →L[ℂ] ℂ where
  toFun f := ∑ y, (a:ℂ)^(4*k) * f (sample a y) * p y
  map_add' f g := by
    simp only [add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  cont := by
    apply continuous_finsetSum
    intro y _
    exact (continuous_const.mul (evaluateAt _).continuous).mul continuous_const

lemma weigh_eq (a : ℝ) (p : Weights N k) (f : 𝓢(Points k,ℂ)) :
    weigh a p f = ∑ y, (a:ℂ)^(4*k) * f (sample a y) * p y := rfl

abbrev Marks (L : Regulators) (k : ℕ) := ∀ n, Weights (L.N n) k

def sampled (L : Regulators) (p : Marks L k) (n : ℕ) := weigh (L.a n) (p n)

def Reads (L : Regulators) (p : Marks L k) (D : 𝓢(Points k,ℂ) → ℂ) :=
  ∀ f, TimeOrdered f → Tendsto (fun n => sampled L p n f) atTop (𝓝 (D f))

def slide (L : Regulators) (p : Marks L k) (f : 𝓢(Points k,ℂ)) (v : Points k)
    (n : ℕ) (t : ℝ) := sampled L p n (shift f (-v) t)

lemma slide_zero (L : Regulators) (p : Marks L k) (f : 𝓢(Points k,ℂ)) (v : Points k)
    (n : ℕ) : slide L p f v n 0 = sampled L p n f := by rw [slide,shift_zero]

lemma slide_derivative (L : Regulators) (p : Marks L k) (f : 𝓢(Points k,ℂ)) (v : Points k)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (slide L p f v n) (slide L p (diff v f) v n t) t := by
  simp only [slide,sampled,weigh_eq]
  apply HasDerivAt.fun_sum
  intro x _
  exact ((shift_derivative f (sample (L.a n) x) v t).const_mul _).mul_const _

end ChargeLimit.LatticeWard
