import FreeReferenceNullPoint
import PhysicalSpinorChart
import JetProbe

/-! The actual positive-energy Weyl chart separates finite covariant
letter rosters. Multilinearity then extends vanishing of every physical
open-wave tuple to arbitrary dual evaluations on that same roster. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open LatticeDag.RingSplit.FreeModel
namespace LinearJets.RadialGaussian
open FreeRealForm

def physicalPoint(z:Fin 2→ℂ):Point:=
  Sum.elim z(fun i=>if i=0 then conj(z 1) else -conj(z 0))

def physicalRead(z:Fin 2→ℂ)(a:Fin 3)(c:Bool):Module.Dual ℂ Lett:=
  readWave(physicalPoint z,a,c)

theorem physical_spin_zero(P:Spin)
    (h:∀ z:Fin 2→ℂ,P.eval(physicalPoint z)=0):P=0:=by
  let π:Fin 2≃Fin 2:=Equiv.swap 0 1
  let σ:Fin 2→ℂ:=fun i=>if i=0 then 1 else -1
  apply signed_pairs_zero π σ (fun i=>by fin_cases i<;>simp[σ]) P
  intro z
  have e:Sum.elim z(fun i=>σ i*conj(z(π i)))=physicalPoint z:=by
    funext i
    cases i with
    | inl i=>rfl
    | inr i=>fin_cases i<;>simp[physicalPoint,σ,π]
  rw[e]
  exact h z

theorem physical_wave_separates(x:Lett)
    (h:∀ z a c,physicalRead z a c x=0):x=0:=by
  funext a
  apply Prod.ext
  · change (x a).1=0
    apply physical_spin_zero
    intro z
    exact h z a false
  · change (x a).2=0
    apply physical_spin_zero
    intro z
    exact h z a true

def physicalRoster {ι:Type}(x:ι→Lett):Set(ι→ℂ):=
  {f|∃ z a c,f=fun i=>physicalRead z a c(x i)}

theorem physical_dual_span {ι:Type}[Fintype ι][DecidableEq ι]
    (x:ι→Lett)(f:Module.Dual ℂ Lett):
    (fun i=>f(x i))∈Submodule.span ℂ(physicalRoster x):=by
  classical
  rw[←Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have a:∑ i,l(Pi.single i 1) • x i=0:=by
    apply physical_wave_separates
    intro z a c
    rw[dual_sum]
    exact (Submodule.mem_dualAnnihilator _).mp hl _
      (Submodule.subset_span ⟨z,a,c,rfl⟩)
  rw[←dual_sum,a,map_zero]

/-- Slot-by-slot extension of a multilinear identity from actual
physical evaluations on finite leg rosters to their full span. The
rosters may differ by slot (even, odd, color, or field component). -/
theorem extend_physical_multilinear
    {J ι:Type}[Fintype J][DecidableEq J][Fintype ι][DecidableEq ι]
    (roster:J→ι→Lett)
    (M:MultilinearMap ℂ(fun _ :J=>ι→ℂ)ℂ)
    (hz:∀ u:(J→ι→ℂ),(∀ j,u j∈physicalRoster(roster j))→M u=0)
    (f:J→Module.Dual ℂ Lett):
    M(fun j i=>f j(roster j i))=0:=by
  classical
  let x:J→ι→ℂ:=fun j i=>f j(roster j i)
  let y:J→ι→ℂ:=fun j i=>physicalRead (fun _=>0) 0 false (roster j i)
  have hy:∀j,y j∈physicalRoster(roster j):=fun j=>⟨fun _=>0,0,false,rfl⟩
  have hx:∀j,x j∈Submodule.span ℂ(physicalRoster(roster j)):=
    fun j=>physical_dual_span _ _
  have principle:∀ S:Finset J,∀ y':J→ι→ℂ,
      (∀ i,y' i∈physicalRoster(roster i))→M(S.piecewise x y')=0:=by
    intro T
    induction T using Finset.induction_on with
    | empty=>intro u hu; simpa using hz u hu
    | insert a T ha ihT=>
      intro u hu
      rw[Finset.piecewise_insert]
      let ℓ: (ι→ℂ)→ₗ[ℂ]ℂ:=M.toLinearMap(T.piecewise x u)a
      change ℓ(x a)=0
      have hspan:Submodule.span ℂ(physicalRoster(roster a))≤LinearMap.ker ℓ:=by
        apply Submodule.span_le.mpr
        intro z hz
        change M(Function.update(T.piecewise x u)a z)=0
        have e:Function.update(T.piecewise x u)a z=T.piecewise x(Function.update u a z):=by
          funext b
          by_cases h:b=a
          · subst b;simp[ha]
          · simp[Function.update_of_ne h]
        rw[e]
        apply ihT
        intro b
        by_cases h:b=a
        · subst b;simpa using hz
        · simpa[Function.update_of_ne h] using hu b
      exact hspan(hx a)
  simpa [x] using principle Finset.univ y hy

#print axioms LinearJets.RadialGaussian.physical_wave_separates
#print axioms LinearJets.RadialGaussian.physical_dual_span
#print axioms LinearJets.RadialGaussian.extend_physical_multilinear
end LinearJets.RadialGaussian
