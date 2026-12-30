import Mathlib
namespace XuGap.ActualOuterMultiCurrent851
open scoped BigOperators
noncomputable section
abbrev Exponent (r:ℕ) := Fin r → Fin 4 → ℕ
abbrev VectorSlots (r:ℕ) := Fin r → Fin 4
def bump {r:ℕ} (a:Exponent r) (j:Fin r) (v:Fin 4) : Exponent r :=
  Function.update a j (fun u => a j u + if u=v then 1 else 0)
def lower {r:ℕ} (a:Exponent r) (j:Fin r) (v:Fin 4) : Exponent r :=
  Function.update a j (fun u => a j u - if u=v then 1 else 0)
def degree {r:ℕ} (a:Exponent r):ℕ := ∑ j,∑ u,a j u
theorem zeroGroupCoefficient {r:ℕ} (c:Exponent r→VectorSlots r→ℂ)
    (hT:∀ j : Fin r, ∀ a i,
      ∑ v:Fin 4, (if 0<a j v then c (lower a j v) (Function.update i j v) else 0)=0)
    (a:Exponent r) (i:VectorSlots r) (j:Fin r) (hz:∀v,a j v=0) : c a i=0 := by
  have h:=hT j (bump a j (i j)) i
  have hpoint (v:Fin 4): (bump a j (i j)) j v = if v=i j then 1 else 0 := by
    simp [bump,hz]
  have hlow : lower (bump a j (i j)) j (i j)=a := by
    funext k v
    by_cases hk:k=j
    · subst k
      simp [lower,bump]
    · simp [lower,bump,hk]
  simp_rw [hpoint] at h
  have he (v:Fin 4):
      (if 0<(if v=i j then 1 else 0) then c (lower (bump a j (i j)) j v) (Function.update i j v) else 0) =
      (if v=i j then c a i else 0) := by
    by_cases hv:v=i j
    · subst v; simp [hlow]
    · simp [hv]
  simp_rw [he] at h
  simpa using h
theorem actualOuterDegreeVanishing {r d:ℕ} (hd:d<r)
    (c:Exponent r→VectorSlots r→ℂ)
    (hT:∀ j : Fin r, ∀ a i,
      ∑ v:Fin 4, (if 0<a j v then c (lower a j v) (Function.update i j v) else 0)=0)
    (hD:∀a i,d<degree a→c a i=0) :
    ∀a i,c a i=0 := by
  intro a i
  by_cases h:d<degree a
  · exact hD a i h
  · have hj:∃j:Fin r,∑v:Fin 4,a j v=0:=by
      by_contra! hh
      have hone (j:Fin r):1≤∑v:Fin 4,a j v:=Nat.one_le_iff_ne_zero.mpr (hh j)
      have hs:(∑_j:Fin r,1)≤∑j:Fin r,∑v:Fin 4,a j v:=Finset.sum_le_sum (fun j _=>hone j)
      simp [degree] at h
      simp at hs
      omega
    obtain ⟨j,hj⟩:=hj
    have hz:∀v,a j v=0:=by simpa using hj
    exact zeroGroupCoefficient c hT a i j hz
end
end XuGap.ActualOuterMultiCurrent851
#print axioms XuGap.ActualOuterMultiCurrent851.zeroGroupCoefficient
#print axioms XuGap.ActualOuterMultiCurrent851.actualOuterDegreeVanishing
