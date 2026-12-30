import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualThermalOwnerSchurSupport948
noncomputable section
variable {B O X Y:Type} [Fintype B] [DecidableEq B] [DecidableEq O]

/-- Actual finite weighted row block partition is the genuine
original H500 seed-component owner of each complete B row. -/
def ownerBlock (owner:B→O) (M:Matrix B B ℝ) : Prop :=
  ∀ i j,owner i≠owner j→M i j=0

def ownerProj (owner:B→O) (o:O) : Matrix B B ℝ :=
  Matrix.diagonal (fun i=>if owner i=o then 1 else 0)

theorem ownerBlock_comm (owner:B→O) (V:Matrix B B ℝ) (h:ownerBlock owner V) (o:O) :
    ownerProj owner o*V=V*ownerProj owner o := by
  ext i j
  simp only [ownerProj,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hi:owner i=o <;> by_cases hj:owner j=o
  · simp [hi,hj]
  · have hn:owner i≠owner j:=fun e=>hj (e.symm.trans hi)
    simp [hi,hj,h i j hn]
  · have hn:owner i≠owner j:=fun e=>hi (e.trans hj)
    simp [hi,hj,h i j hn]
  · simp [hi,hj]

/-- Actual dense inverse may mix every row of its own owner, but
cannot read a different owner block. Genuine positive weighted
gap supplies two-sided inverse, no weighted spatial decay assumed. -/
theorem inverseOwnerBlock (owner:B→O) (V R:Matrix B B ℝ)
    (h:ownerBlock owner V) (hVR:V*R=1) (hRV:R*V=1) :
    ownerBlock owner R := by
  intro i j hn
  have hc:=ownerBlock_comm owner V h (owner i)
  have hr:ownerProj owner (owner i)*R=R*ownerProj owner (owner i) := by
    calc
      _ = (R*V)*(ownerProj owner (owner i)*R) := by rw [hRV,Matrix.one_mul]
      _ = R*(V*ownerProj owner (owner i))*R := by noncomm_ring
      _ = R*(ownerProj owner (owner i)*V)*R := by rw [hc]
      _ = (R*ownerProj owner (owner i))*(V*R) := by noncomm_ring
      _ = _ := by rw [hVR,Matrix.mul_one]
  have he:=congrArg (fun M:Matrix B B ℝ=>M i j) hr
  simpa [ownerProj,Matrix.diagonal_mul,Matrix.mul_diagonal,Ne.symm hn] using he

/-- Exact same-owner inverse entries are determined by the actual
same-owner block only, even if the other owner blocks change. -/
theorem inverseOwner_local (owner:B→O) (V V' R R':Matrix B B ℝ) (o:O)
    (hV:ownerBlock owner V) (hV':ownerBlock owner V')
    (hVR:V*R=1) (hRV:R*V=1) (hV'R':V'*R'=1) (hR'V':R'*V'=1)
    (hsame:∀ i j,owner i=o→ owner j=o→V i j=V' i j)
    (i j:B) (hi:owner i=o) (hj:owner j=o) :
    R i j=R' i j := by
  have hR:=inverseOwnerBlock owner V R hV hVR hRV
  have hR':=inverseOwnerBlock owner V' R' hV' hV'R' hR'V'
  have h: R-R'=R*(V'-V)*R' := by
    calc
      _ = R*(V'*R')-(R*V)*R' := by rw [hV'R',hRV,Matrix.mul_one,Matrix.one_mul]
      _ = _ := by noncomm_ring
  have he: (R*(V'-V)*R') i j=0 := by
    simp only [Matrix.mul_apply,Matrix.sub_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk:owner k=o
    · have hinner:∑ l, R i l*(V' l k-V l k)=0 := by
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl:owner l=o
        · rw [hsame l k hl hk,sub_self,mul_zero]
        · rw [hR i l (by intro hh; exact hl (hh.symm.trans hi)),zero_mul]
      rw [hinner,zero_mul]
    · rw [hR' k j (by intro hh; exact hk (hh.trans hj)),mul_zero]
  have he':=congrArg (fun M:Matrix B B ℝ=>M i j) h
  simp only [Matrix.sub_apply,he] at he'
  exact sub_eq_zero.mp he'

/-- Actual ordinary (finite path) shoulder's POSSIBLE owner list,
before any weight or coefficient evaluation. -/
def touchedOwners (owner:B→O) (potential:X→Finset B) (x:X) : Finset O := by
  classical
  exact (potential x).image owner

/-- A proof shoulder times the dense weighted owner inverse only
depends on the genuine owner's numerical coefficient list if that
owner is among the PREDECLARED possible reads. No numerical
zero is used to choose its support after evaluation. -/
theorem shoulderOwner_local (owner:B→O) (potential:X→Finset B)
    (S:Matrix X B ℝ) (R R':Matrix B B ℝ)
    (hS:∀ x b,b∉potential x→S x b=0)
    (hR:ownerBlock owner R) (hR':ownerBlock owner R')
    (x:X) (j:B)
    (he:∀ b,owner b∈touchedOwners owner potential x→ owner b=owner j→ R b j=R' b j) :
    (S*R) x j=(S*R') x j := by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb:b∈potential x
  · by_cases ho:owner b=owner j
    · rw [he b (Finset.mem_image_of_mem _ hb) ho]
    · rw [hR b j ho,hR' b j ho]
  · rw [hS x b hb,zero_mul,zero_mul]

end
end XuGap.OriginalActualThermalOwnerSchurSupport948
#print axioms XuGap.OriginalActualThermalOwnerSchurSupport948.inverseOwnerBlock
#print axioms XuGap.OriginalActualThermalOwnerSchurSupport948.inverseOwner_local
#print axioms XuGap.OriginalActualThermalOwnerSchurSupport948.shoulderOwner_local
