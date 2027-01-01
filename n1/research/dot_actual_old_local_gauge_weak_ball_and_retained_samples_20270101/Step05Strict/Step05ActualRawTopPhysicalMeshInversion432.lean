import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
open AddChar ZMod
variable {n:ℕ}[NeZero n]

/-- Actual PHYSICAL four-periodic position mesh, no fermion AP
seam. This is the same coordinate type as Paper.Lattice. -/
abbrev RawTopPhysicalMeshSite432(n:ℕ):=Fin 4→ZMod n

def rawTopPhysicalMeshWave432(m x:RawTopPhysicalMeshSite432 n):ℂ:=
  ∏i:Fin 4,ZMod.stdAddChar (m i*x i)

theorem rawTopPhysicalMeshCharSum432(t:ZMod n):
    (∑i:ZMod n,ZMod.stdAddChar (t*i))=if t=0 then (n:ℂ) else 0:=by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

theorem rawTopPhysicalMeshWaveSub432(m x y:RawTopPhysicalMeshSite432 n):
    rawTopPhysicalMeshWave432 m x*rawTopPhysicalMeshWave432 m (-y)=
      rawTopPhysicalMeshWave432 m (x-y):=by
  unfold rawTopPhysicalMeshWave432
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←map_add_eq_mul]
  congr 1
  simp [Pi.neg_apply,Pi.sub_apply]
  ring

theorem rawTopPhysicalMeshWaveSum432(x y:RawTopPhysicalMeshSite432 n):
    (∑m:RawTopPhysicalMeshSite432 n,rawTopPhysicalMeshWave432 m (x-y))=
      if x=y then (n:ℂ)^4 else 0:=by
  classical
  unfold rawTopPhysicalMeshWave432
  rw [←Fintype.prod_sum (fun i (k:ZMod n)=>ZMod.stdAddChar (k*(x-y) i))]
  simp_rw [mul_comm _ ((x-y) _),rawTopPhysicalMeshCharSum432]
  by_cases h:x=y
  · subst y
    simp
  · have hxy:∃i:Fin 4,x i≠y i:=by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩:=hxy
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Pi.sub_apply,sub_ne_zero.mpr hi]

def rawTopPhysicalMeshAmp432{I:Type*}(V:RawTopPhysicalMeshSite432 n→I→ℂ)
    (m:RawTopPhysicalMeshSite432 n)(a:I):ℂ:=
  ((n:ℂ)^4)⁻¹*(∑y:RawTopPhysicalMeshSite432 n,
      rawTopPhysicalMeshWave432 m (-y)*V y a)

/-- Exact true complete physical finite mesh expansion. The
factor n^-4 belongs to the Fourier inverse, never to a rooted
scalar coefficient or hard two-cell normalization. -/
theorem rawTopPhysicalMeshInversion432{I:Type*}(V:RawTopPhysicalMeshSite432 n→I→ℂ)
    (x:RawTopPhysicalMeshSite432 n)(a:I):
    (∑m:RawTopPhysicalMeshSite432 n,rawTopPhysicalMeshWave432 m x*
      rawTopPhysicalMeshAmp432 V m a)=V x a:=by
  classical
  unfold rawTopPhysicalMeshAmp432
  let D:ℂ:=((n:ℂ)^4)⁻¹
  calc
    _=D*∑m:RawTopPhysicalMeshSite432 n,∑y:RawTopPhysicalMeshSite432 n,
      (rawTopPhysicalMeshWave432 m x*rawTopPhysicalMeshWave432 m (-y))*V y a:=by
      simp_rw [D,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _=D*∑y:RawTopPhysicalMeshSite432 n,
      (∑m:RawTopPhysicalMeshSite432 n,rawTopPhysicalMeshWave432 m (x-y))*V y a:=by
      simp_rw [rawTopPhysicalMeshWaveSub432,Finset.sum_mul]
      rw [Finset.sum_comm]
    _=D*((n:ℂ)^4*V x a):=by
      simp [rawTopPhysicalMeshWaveSum432,ite_mul,eq_comm]
    _=V x a:=by
      have hn:((n:ℂ)^4)≠0:=pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
      unfold D
      rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalMeshInversion432
