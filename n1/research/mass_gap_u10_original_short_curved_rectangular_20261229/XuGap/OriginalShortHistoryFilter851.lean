import XuGap.OriginalShortBox851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
abbrev OriginalShortMomentum851:=Fin 4→ℝ
/-- Literal positive alias representative; centered representatives of
periodic original kernels are equivalent without removing a mode. -/
def originalShortAliased851 (M:ℕ)(p:OriginalShortMomentum851)(r:Fin 4→Fin M):OriginalShortMomentum851:=
  fun i=>(p i+2*Real.pi*(r i).val)/(M:ℝ)
variable (L M m:ℕ)(hL:0<L)(hM:0<M)
include hL hM in
theorem originalShortAliasNested851 (p:OriginalShortMomentum851)(l:Fin 4→Fin L)(r:Fin 4→Fin M):
    originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r))=
      originalShortAliased851 M (originalShortAliased851 L p l) r:=by
  funext i
  have he:=originalShortAliasMomentum851 L M hL hM (p i) (2*Real.pi) l r i
  have hM':(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  change (p i+2*Real.pi*((originalShortAliasEquiv851 L M (l,r) i).val:ℝ))/((M*L:ℕ):ℝ)=_
  apply (eq_div_iff hM').mpr
  simpa [originalShortAliased851,mul_comm] using he
include hL hM in
theorem originalShortAliasBoxNested851 (p:OriginalShortMomentum851)(l:Fin 4→Fin L)(r:Fin 4→Fin M):
    originalShortBox851 L (fun i=>(M:ℝ)*originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r)) i)=
      originalShortBox851 L (originalShortAliased851 L p l):=by
  have he:(fun i=>(M:ℝ)*originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r)) i)=
    (fun i=>originalShortAliased851 L p l i+2*Real.pi*((r i).val:ℝ)):=by
    funext i
    exact originalShortAliasMomentum851 L M hL hM (p i) (2*Real.pi) l r i
  rw [he]
  exact originalShortBox_period851 L (originalShortAliased851 L p l) (fun i=>(r i).val)
variable (older:OriginalShortMomentum851→ℝ) (kernel:OriginalShortMomentum851→ℝ)
/-- Original finer filter product retains its actual earlier history;
one literal new factor at order m is multiplied in, not refitted. -/
def originalShortCombinedFilter851 (q:OriginalShortMomentum851):ℝ:=
  originalShortBox851 L (fun i=>(M:ℝ)*q i)^m*older q
def originalShortFilterRead851 (M:ℕ)(F:OriginalShortMomentum851→ℝ)(K:OriginalShortMomentum851→ℝ)
    (p:OriginalShortMomentum851):ℝ:=
  (∑ r:Fin 4→Fin M,F (originalShortAliased851 M p r)^2*K (originalShortAliased851 M p r))/(M:ℝ)
include hL hM in
/-- Exact component of Spin history(2), from splitting every literal
alias of the actual full filter. The weight h_L^(2m)/L is the square
of that same normalized rectangular multiplier, with no fresh start. -/
theorem originalShortHistoryFilter_eq851 (p:OriginalShortMomentum851):
    originalShortFilterRead851 (M*L) (originalShortCombinedFilter851 L M m older) kernel p=
    ∑ l:Fin 4→Fin L,(originalShortBox851 L (originalShortAliased851 L p l)^(2*m)/(L:ℝ))*
      originalShortFilterRead851 M older kernel (originalShortAliased851 L p l):=by
  unfold originalShortFilterRead851
  rw [originalShortAliasSum851 L M]
  simp only [originalShortCombinedFilter851]
  have he (l:Fin 4→Fin L)(r:Fin 4→Fin M):
      (originalShortBox851 L (fun i=>(M:ℝ)*originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r)) i)^m*
        older (originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r))))^2*
        kernel (originalShortAliased851 (M*L) p (originalShortAliasEquiv851 L M (l,r)))=
      originalShortBox851 L (originalShortAliased851 L p l)^(2*m)*
        (older (originalShortAliased851 M (originalShortAliased851 L p l) r)^2*
        kernel (originalShortAliased851 M (originalShortAliased851 L p l) r)):=by
    rw [originalShortAliasBoxNested851 L M hL hM,originalShortAliasNested851 L M hL hM]
    rw [mul_pow,show 2*m=m*2 by omega,pow_mul]
    ring
  simp_rw [he,←Finset.mul_sum]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  have hL':(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hM':(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  push_cast
  field_simp [hM',hL']
  ring_nf
  simp
#print axioms originalShortAliasNested851
#print axioms originalShortAliasBoxNested851
#print axioms originalShortHistoryFilter_eq851
end
end XuGap.NativeSchwartz
