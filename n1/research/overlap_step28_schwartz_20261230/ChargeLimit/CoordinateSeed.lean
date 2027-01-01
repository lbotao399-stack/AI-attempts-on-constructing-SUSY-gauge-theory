import ChargeLimit.CoordinateField

/-! The prescribed seed has exactly the coarse coordinate mass. The measured coordinates respect every group constraint. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

open Bounds (Coarse embed)

lemma entry_seed (A : Tree.Links N) {i : Index N} (h : i ∉ Finset.univ.image (embed N)) :
    seed N A i = 0 := by
  have he : i.1 ∉ range (Haar.straight N) := by
    rintro ⟨j,hj⟩
    exact h (Finset.mem_image.mpr ⟨(j,i.2),Finset.mem_univ _,Prod.ext hj rfl⟩)
  rw [component,dif_neg he]

lemma seed_mass (A : Tree.Links N) : sq (seed N A) = Forest.mass A := by
  have h : sq (seed N A) = ∑ j : Coarse N, (A j.2 j.1.2 j.1.1)^2 := by
    rw [sq,← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embed N)))
      (fun i _ hi => by rw [entry_seed A hi,zero_pow (by decide)])]
    rw [Finset.sum_image (embed N).injective.injOn]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (crossing A i.1 i.2)
  rw [h]
  simp only [Coarse,Edge,Fintype.sum_prod_type,Forest.mass,Whitney.edgeMass,Whitney.mass]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

lemma seed_fiber (A : Tree.Links N) : Fiber A (seed N A) := by
  rw [Fiber,sub_self]
  exact free_zero

lemma group_fiber (h : Forest.Fixed U) :
    Fiber (data (fermionLinks U)) (encode (data U)) := by
  rintro ⟨e,a⟩ ⟨p|q,he⟩
  · change TreeHaar.branch N p = e at he
    subst e
    rw [Pi.sub_apply,root,sub_zero]
    change log (U (TreeHaar.branch N p)) a = 0
    rw [TreeHaar.fixed_iff.mp h p,log_one]
    rfl
  change Haar.straight N q = e at he
  subst e
  rw [Pi.sub_apply,crossing,sub_eq_zero]
  change log (U (Haar.straight N q)) a = log (fermionLinks U q) a
  rw [TreeHaar.last_eq h]

lemma reduced_fiber (h : fermionLinks U = V) :
    Fiber (data V) (encode (data (Forest.reduce U))) := by
  have he := group_fiber (Forest.fixed U)
  rwa [Forest.product,h] at he

end Coordinates

end ChargeLimit.Chart
