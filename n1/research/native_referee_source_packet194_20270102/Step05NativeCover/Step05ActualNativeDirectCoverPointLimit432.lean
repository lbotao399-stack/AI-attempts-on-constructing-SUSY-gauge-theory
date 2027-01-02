import Step05ActualNativeDirectCellWindow432
import Mathlib.Analysis.Normed.Group.Tannery
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open scoped Topology BigOperators
open Filter
local notation "MC" n=>n+1
local instance directCoverN(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero n⟩
def rawTopNativeDirectCoverPeriodSum432(K:(Fin 4→ℤ)→ℝ)(z:Fin 4→ℤ)(n:ℕ):ℝ:=
  ∑'w:Fin 4→ℤ,if (fun j=>(w j:ZMod (MC n)))=(fun j=>(z j:ZMod (MC n))) then K w else 0

theorem rawTopNativeDirectCoverPointLimit432(K:(Fin 4→ℤ)→ℝ)(hK:Summable (fun z=>|K z|))(z:Fin 4→ℤ):
    Tendsto (rawTopNativeDirectCoverPeriodSum432 K z) atTop (𝓝 (K z)):=by
  classical
  let F:=fun (n:ℕ)(w:Fin 4→ℤ)=>
    if (fun j=>(w j:ZMod (MC n)))=(fun j=>(z j:ZMod (MC n))) then K w else 0
  let G:=fun w:Fin 4→ℤ=>if w=z then K w else 0
  have hG:(∑'w:Fin 4→ℤ,G w)=K z:=by unfold G;simp
  rw [←hG]
  change Tendsto (fun n=>∑'w,F n w) atTop (𝓝 (∑'w,G w))
  apply tendsto_tsum_of_dominated_convergence (G:=ℝ) (f:=F) (g:=G) hK
  · intro w
    let P:=∑a:Fin 4,((z a).natAbs+(w a).natAbs)
    have hz(a:Fin 4):|z a|≤(P:ℤ):=by
      rw [←Int.natCast_natAbs]
      exact_mod_cast (show (z a).natAbs≤P from (Nat.le_add_right _ _).trans
        (Finset.single_le_sum (f:=fun b:Fin 4=>((z b).natAbs+(w b).natAbs)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)))
    have hw(a:Fin 4):|w a|≤(P:ℤ):=by
      rw [←Int.natCast_natAbs]
      exact_mod_cast (show (w a).natAbs≤P from (Nat.le_add_left _ _).trans
        (Finset.single_le_sum (f:=fun b:Fin 4=>((z b).natAbs+(w b).natAbs)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)))
    have hev:∀ᶠ n in atTop,F n w=G w:=by
      filter_upwards [eventually_ge_atTop (2*P)] with n hn
      have h:(fun j=>(w j:ZMod (MC n)))=(fun j=>(z j:ZMod (MC n)))↔w=z:=by
        exact ⟨rawTopNativeDirectLiftNoAlias432 P (by omega) w z hw hz,fun h=>by subst w;rfl⟩
      unfold F G
      simp only [h]
    exact Tendsto.congr' (hev.mono (fun _ hn=>hn.symm)) tendsto_const_nhds
  · exact Eventually.of_forall (fun n w=>by unfold F;split <;> simp [Real.norm_eq_abs])

def rawTopNativeDirectCoverCellEntry432{C D:Type}(K:C→D→(Fin 4→ℤ)→ℝ)
    (n:ℕ)(x:NativeSite (MC n)×C)(y:NativeSite (MC n)×D):ℝ:=
  ∑'w:Fin 4→ℤ,if x.1+(fun j=>(w j:ZMod (MC n)))=y.1 then K x.2 y.2 w else 0

theorem rawTopNativeDirectCoverCellEntryRead432{C D:Type}(K:C→D→(Fin 4→ℤ)→ℝ)
    (n:ℕ)(x y:Fin 4→ℤ)(c:C)(d:D):
    rawTopNativeDirectCoverCellEntry432 K n (fun j=>(x j:ZMod (MC n)),c) (fun j=>(y j:ZMod (MC n)),d)=
      rawTopNativeDirectCoverPeriodSum432 (K c d) (y-x) n:=by
  classical
  unfold rawTopNativeDirectCoverCellEntry432 rawTopNativeDirectCoverPeriodSum432
  apply tsum_congr
  intro w
  have h:(fun j=>(x j:ZMod (MC n)))+(fun j=>(w j:ZMod (MC n)))=(fun j=>(y j:ZMod (MC n)))↔
      (fun j=>(w j:ZMod (MC n)))=(fun j=>((y-x) j:ZMod (MC n))):=by
    constructor
    · intro h;funext j
      have hh:=congrFun h j
      change (x j:ZMod (MC n))+(w j:ZMod (MC n))=(y j:ZMod (MC n)) at hh
      change (w j:ZMod (MC n))=((y j-x j:ℤ):ZMod (MC n))
      rw [Int.cast_sub]
      exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hh)
    · intro h;funext j
      have hh:=congrFun h j
      change (w j:ZMod (MC n))=((y j-x j:ℤ):ZMod (MC n)) at hh
      rw [Int.cast_sub] at hh
      change (x j:ZMod (MC n))+(w j:ZMod (MC n))=(y j:ZMod (MC n))
      rw [hh];abel
  simp only [Prod.fst,Prod.snd,h]

theorem rawTopNativeDirectCoverCellEntryLimit432{C D:Type}(K:C→D→(Fin 4→ℤ)→ℝ)
    (x y:Fin 4→ℤ)(c:C)(d:D)(hAbs:Summable (fun z=>|K c d z|)):
    Tendsto (fun n:ℕ=>rawTopNativeDirectCoverCellEntry432 K n
      (fun j=>(x j:ZMod (MC n)),c) (fun j=>(y j:ZMod (MC n)),d)) atTop (𝓝 (K c d (y-x))):=by
  simp_rw [rawTopNativeDirectCoverCellEntryRead432]
  exact rawTopNativeDirectCoverPointLimit432 _ hAbs _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectCoverPointLimit432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectCoverCellEntryLimit432
