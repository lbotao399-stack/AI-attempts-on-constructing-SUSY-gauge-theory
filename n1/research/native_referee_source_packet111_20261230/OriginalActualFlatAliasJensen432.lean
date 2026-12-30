import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open scoped Matrix BigOperators
namespace OriginalActualFlatGraph
open XuGap.ActualFiniteSU2OverlapU01
def vSq (v : Fin 4 → ℝ) : ℝ := ∑ μ, v μ ^ 2

def graphScale (v : Fin 4 → ℝ) : ℝ := 1+vSq v

theorem graphScale_pos (v : Fin 4 → ℝ) : 0 < graphScale v := by
  have h : 0 ≤ vSq v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold graphScale
  linarith

noncomputable def aliasGramFactor (vf vc : Fin 4 → ℝ) (t : ℂ) : ℝ :=
  Complex.normSq t * graphScale vf / graphScale vc

theorem aliasGramFactor_nonneg (vf vc : Fin 4 → ℝ) (t : ℂ) :
    0 ≤ aliasGramFactor vf vc t :=
  div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (graphScale_pos _).le)
    (graphScale_pos _).le

noncomputable def bareWeight (v : Fin 4 → ℝ) : ℝ := vSq v / graphScale v

theorem bareWeight_nonneg (v : Fin 4 → ℝ) : 0 ≤ bareWeight v :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (graphScale_pos _).le

noncomputable def stationaryAliasWeight {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) : ℝ :=
  L⁻¹ * ∑ i, w i * aliasGramFactor (vf i) vc (t i)

theorem stationaryAliasWeight_nonneg {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ stationaryAliasWeight L vf vc t w :=
  mul_nonneg (inv_nonneg.mpr hL.le) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (aliasGramFactor_nonneg _ _ _)))

abbrev Momentum := Fin 4 → ℝ

def historyWidth (ratio : ℕ → ℕ) (s N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico s N, ratio j

noncomputable def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

noncomputable def centeredBox (M : ℕ) (q : Momentum) : ℝ :=
  ∏ μ, centeredBoxRatio M (q μ)

noncomputable def aliasMomentum (M : ℕ) (p : Momentum) (l : Fin 4 → Fin M) :
    Momentum :=
  fun μ => (p μ + 2*Real.pi*(l μ).val)/(M:ℝ)

noncomputable def wilsonK (q : Momentum) : ℝ :=
  -1 + ∑ μ, (1-Real.cos (q μ))

noncomputable def wilsonOmegaSq (q : Momentum) : ℝ :=
  wilsonK q^2 + ∑ μ, Real.sin (q μ)^2

noncomputable def historyFilter (ratio order : ℕ → ℕ) (s N : ℕ)
    (q : Momentum) : ℝ :=
  ∏ j ∈ Finset.Ico s N,
    centeredBox (ratio j) (fun μ => (historyWidth ratio (j+1) N : ℝ)*q μ) ^ order j

noncomputable def historyVector (ratio order : ℕ → ℕ) (s N : ℕ)
    (p : Momentum) : Momentum :=
  let M := historyWidth ratio s N
  fun μ => (M:ℝ)⁻¹ * ∑ l : Fin 4 → Fin M,
    (historyFilter ratio order s N (aliasMomentum M p l))^2 *
      (Real.sin (aliasMomentum M p l μ)/
        (Real.sqrt (wilsonOmegaSq (aliasMomentum M p l)) +
            wilsonK (aliasMomentum M p l)))

noncomputable def historyT (ratio order : ℕ → ℕ) (s : ℕ)
    (p : Momentum) (l : Fin 4 → Fin (ratio s)) : ℂ :=
  (Real.sqrt ((ratio s : ℝ)⁻¹) *
    centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s : ℝ)

theorem historyWidth_bare (ratio : ℕ → ℕ) (N : ℕ) :
    historyWidth ratio N N = 1 := by simp [historyWidth]

theorem historyFilter_bare (ratio order : ℕ → ℕ) (N : ℕ)
    (q : Momentum) : historyFilter ratio order N N q = 1 := by simp [historyFilter]

theorem historyVector_bare (ratio order : ℕ → ℕ) (N : ℕ) (p : Momentum)
    (μ : Fin 4) :
    historyVector ratio order N N p μ =
      Real.sin (p μ)/(Real.sqrt (wilsonOmegaSq p)+wilsonK p) := by
  unfold historyVector
  have hm : historyWidth ratio N N = 1 := historyWidth_bare ratio N
  have hall (l : Fin 4 → Fin (historyWidth ratio N N)) :
      aliasMomentum (historyWidth ratio N N) p l = p := by
    funext ν
    have hv : (l ν).val = 0 := by
      have hb := (l ν).isLt
      omega
    unfold aliasMomentum
    simp [hv,hm]
  simp [historyFilter_bare, hall, hm]

noncomputable def actualHistoryWeight (ratio order : ℕ → ℕ) (N : ℕ) :
    ℕ → Momentum → ℝ
  | 0, p => bareWeight (historyVector ratio order N N p)
  | k+1, p =>
    let s := N-(k+1)
    stationaryAliasWeight (ratio s : ℝ)
      (fun l : Fin 4 → Fin (ratio s) =>
        historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l))
      (historyVector ratio order s N p)
      (historyT ratio order s p)
      (fun l => actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l))

theorem actualHistoryWeight_nonneg (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) (k : ℕ) (p : Momentum) :
    0 ≤ actualHistoryWeight ratio order N k p := by
  induction k generalizing p with
  | zero => exact bareWeight_nonneg _
  | succ k ih =>
    rw [actualHistoryWeight]
    apply stationaryAliasWeight_nonneg
    · exact_mod_cast hr _
    · intro l
      exact ih _

theorem centeredBoxRatio_periodic (M : ℕ) (hM : Odd M) (q : ℝ) :
    centeredBoxRatio M (q+2*Real.pi) = centeredBoxRatio M q := by
  have h1 : Real.sin ((q+2*Real.pi)/2) = -Real.sin (q/2) := by
    rw [show (q+2*Real.pi)/2=q/2+Real.pi by ring, Real.sin_add_pi]
  have h2 : Real.sin ((M:ℝ)*(q+2*Real.pi)/2) =
      -Real.sin ((M:ℝ)*q/2) := by
    rw [show (M:ℝ)*(q+2*Real.pi)/2=(M:ℝ)*q/2+(M:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi, hM.neg_one_pow]
    ring
  unfold centeredBoxRatio
  rw [h1,h2]
  by_cases h : Real.sin (q/2)=0 <;> simp [h]

theorem historyWidth_pos (ratio : ℕ → ℕ) (s N : ℕ) (hr : ∀ j,0<ratio j) :
    0 < historyWidth ratio s N := by
  unfold historyWidth
  exact Finset.prod_pos (fun j _ => hr j)

def adjacentAliasEquiv (L M : ℕ) :
    ((Fin 4 → Fin L) × (Fin 4 → Fin M)) ≃ (Fin 4 → Fin (M*L)) where
  toFun u := fun μ => finProdFinEquiv (u.2 μ,u.1 μ)
  invFun z := (fun μ => (finProdFinEquiv.symm (z μ)).2,
    fun μ => (finProdFinEquiv.symm (z μ)).1)
  left_inv u := by
    apply Prod.ext <;> funext μ <;> simp
  right_inv z := by
    funext μ
    exact finProdFinEquiv.apply_symm_apply (z μ)

theorem actualAdjacentAlias (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(l:Fin 4→Fin L)(r:Fin 4→Fin M) :
    aliasMomentum M (aliasMomentum L p l) r =
      aliasMomentum (M*L) p (adjacentAliasEquiv L M (l,r)) := by
  funext μ
  unfold aliasMomentum
  change ( (p μ+2*Real.pi*(l μ).val)/(L:ℝ)+2*Real.pi*(r μ).val)/(M:ℝ) =
    (p μ+2*Real.pi*((l μ).val+L*(r μ).val:ℕ))/(M*L:ℕ)
  push_cast
  have hLc:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hMc:(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  field_simp
  ring

theorem actualAliasSumNest (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(f:Momentum→ℝ):
    (∑ u:Fin 4→Fin (M*L),f (aliasMomentum (M*L) p u)) =
      ∑ l:Fin 4→Fin L,∑ r:Fin 4→Fin M,f (aliasMomentum M (aliasMomentum L p l) r) := by
  calc
    _ = ∑ u:(Fin 4→Fin L)×(Fin 4→Fin M),f (aliasMomentum (M*L) p (adjacentAliasEquiv L M u)) :=
      ((adjacentAliasEquiv L M).sum_comp (fun u=>f (aliasMomentum (M*L) p u))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [←actualAdjacentAlias L M hL hM p]

theorem centeredBoxRatio_periodic_nat (L:ℕ)(ho:Odd L)(q:ℝ)(r:ℕ):
    centeredBoxRatio L (q+2*Real.pi*r)=centeredBoxRatio L q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show q+2*Real.pi*(r+1:ℕ)=(q+2*Real.pi*r)+2*Real.pi by push_cast; ring,
      centeredBoxRatio_periodic L ho,ih]

theorem actualFilter_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)(q:Momentum):
    historyFilter ratio order s N q =
      centeredBox (ratio s) (fun μ => (historyWidth ratio (s+1) N:ℝ)*q μ)^order s *
        historyFilter ratio order (s+1) N q := by
  unfold historyFilter
  rw [Finset.prod_eq_prod_Ico_succ_bot hs]

theorem actualWidth_step (ratio:ℕ→ℕ)(s N:ℕ)(hs:s<N):
    historyWidth ratio s N=historyWidth ratio (s+1) N*ratio s := by
  unfold historyWidth
  rw [Finset.prod_eq_prod_Ico_succ_bot hs,mul_comm]

theorem actualFilter_nested (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))
    (p:Momentum)(l:Fin 4→Fin (ratio s))
    (r:Fin 4→Fin (historyWidth ratio (s+1) N)):
    historyFilter ratio order s N
        (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) =
      centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s *
        historyFilter ratio order (s+1) N
          (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) := by
  rw [actualFilter_step ratio order s N hs]
  congr 2
  unfold centeredBox
  apply Finset.prod_congr rfl
  intro μ _
  have hM:(historyWidth ratio (s+1) N:ℝ)≠0:=by
    exact_mod_cast (historyWidth_pos ratio (s+1) N hr).ne'
  dsimp only
  rw [show (historyWidth ratio (s+1) N:ℝ) *
      aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r μ =
        aliasMomentum (ratio s) p l μ + 2*Real.pi*(r μ).val by
      unfold aliasMomentum
      field_simp, centeredBoxRatio_periodic_nat _ ho]

noncomputable def bareMomentumVector (p:Momentum):Momentum :=
  fun μ=>Real.sin (p μ)/(Real.sqrt (wilsonOmegaSq p)+wilsonK p)

noncomputable def actualHistoryA (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum):ℝ :=
  let M := historyWidth ratio s N
  ((M:ℝ)⁻¹)^2 * ∑ l:Fin 4→Fin M,
    historyFilter ratio order s N (aliasMomentum M p l)^2 *
      vSq (bareMomentumVector (aliasMomentum M p l))

theorem actualHistoryA_bare (ratio order:ℕ→ℕ)(N:ℕ)(p:Momentum):
    actualHistoryA ratio order N N p =
      vSq (historyVector ratio order N N p) := by
  unfold actualHistoryA
  have hm : historyWidth ratio N N = 1 := historyWidth_bare ratio N
  have hall (l : Fin 4 → Fin (historyWidth ratio N N)) :
      aliasMomentum (historyWidth ratio N N) p l = p := by
    funext ν
    have hv : (l ν).val = 0 := by have hb := (l ν).isLt; omega
    unfold aliasMomentum
    simp [hv,hm]
  simp only [hall,historyFilter_bare,one_pow,one_mul,hm,Nat.cast_one,inv_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,one_pow,
    one_nsmul]
  congr 1
  funext μ
  exact (historyVector_bare ratio order N p μ).symm

theorem actualHistoryA_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))(p:Momentum):
    actualHistoryA ratio order s N p =
      ((ratio s:ℝ)⁻¹)^2*∑ l:Fin 4→Fin (ratio s),
      centeredBox (ratio s) (aliasMomentum (ratio s) p l)^(2*order s) *
        actualHistoryA ratio order (s+1) N (aliasMomentum (ratio s) p l) := by
  unfold actualHistoryA
  rw [actualWidth_step ratio s N hs]
  dsimp only
  rw [actualAliasSumNest (ratio s) (historyWidth ratio (s+1) N)
    (hr s) (historyWidth_pos ratio (s+1) N hr) p
    (fun q=>historyFilter ratio order s N q^2*vSq (bareMomentumVector q))]
  simp_rw [actualFilter_nested ratio order s N hs hr ho]
  push_cast
  rw [mul_inv_rev,mul_pow]
  simp_rw [show 2*order s=order s*2 by omega,pow_mul,mul_pow]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem actualHistoryT_normSq (ratio order:ℕ→ℕ)(s:ℕ)(p:Momentum)
    (l:Fin 4→Fin (ratio s)):
    Complex.normSq (historyT ratio order s p l) =
      (ratio s:ℝ)⁻¹ * centeredBox (ratio s) (aliasMomentum (ratio s) p l)^(2*order s) := by
  unfold historyT
  rw [Complex.normSq_ofReal,←pow_two,mul_pow,Real.sq_sqrt (by positivity),←pow_mul]
  congr 2
  omega

theorem actualHistoryWeight_direct (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(k:ℕ)(hk:k≤N)(p:Momentum):
    actualHistoryWeight ratio order N k p *
        graphScale (historyVector ratio order (N-k) N p) =
      actualHistoryA ratio order (N-k) N p := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.sub_zero,actualHistoryWeight,bareWeight,actualHistoryA_bare]
    field_simp [(graphScale_pos _).ne']
  | succ k ih =>
    let s := N-(k+1)
    have hs:s<N:=by dsimp [s]; omega
    have hnext:s+1=N-k:=by dsimp [s]; omega
    have hkc:k≤N:=by omega
    rw [actualHistoryWeight]
    change (stationaryAliasWeight (ratio s:ℝ)
      (fun l=>historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l))
      (historyVector ratio order s N p) (historyT ratio order s p)
      (fun l=>actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l))) *
      graphScale (historyVector ratio order s N p) = actualHistoryA ratio order s N p
    rw [actualHistoryA_step ratio order s N hs hr (ho s)]
    unfold stationaryAliasWeight aliasGramFactor
    rw [mul_assoc,Finset.sum_mul]
    simp_rw [actualHistoryT_normSq]
    rw [pow_two]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hread := ih hkc (aliasMomentum (ratio s) p l)
    rw [←hnext] at hread
    rw [←hread]
    field_simp [(graphScale_pos _).ne']

theorem actualAliasVector_Cauchy {I:Type*}[Fintype I]
    (h:I→ℝ)(u:I→Momentum)(hmass:∑ l,h l^2≤1):
    vSq (fun μ=>∑ l,h l^2*u l μ) ≤ ∑ l,h l^2*vSq (u l) := by
  unfold vSq
  calc
    _ ≤ ∑ μ:Fin 4,(∑ l:I,h l^2)*(∑ l:I,h l^2*(u l μ)^2) := by
      apply Finset.sum_le_sum
      intro μ _
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro l _
        positivity
      · intro l _
        positivity
      · intro l _
        ring_nf
        rfl
    _ ≤ ∑ μ:Fin 4,∑ l:I,h l^2*(u l μ)^2 := by
      apply Finset.sum_le_sum
      intro μ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (show 0≤∑ l:I,h l^2*(u l μ)^2 by exact Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

theorem actualHistoryA_nonneg (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum):
    0≤actualHistoryA ratio order s N p := by
  unfold actualHistoryA vSq
  dsimp only
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _=>mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun μ _=>sq_nonneg _))

theorem actualHistoryV_le_A (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum)
    (hMass:∑ l:Fin 4→Fin (historyWidth ratio s N),
      historyFilter ratio order s N (aliasMomentum (historyWidth ratio s N) p l)^2≤1):
    vSq (historyVector ratio order s N p)≤actualHistoryA ratio order s N p := by
  let M:=historyWidth ratio s N
  let h:=fun l:Fin 4→Fin M=>historyFilter ratio order s N (aliasMomentum M p l)
  let u:=fun l:Fin 4→Fin M=>fun μ:Fin 4=>(M:ℝ)⁻¹*bareMomentumVector (aliasMomentum M p l) μ
  have hc:=actualAliasVector_Cauchy h u hMass
  have hv:historyVector ratio order s N p=fun μ=>∑ l,h l^2*u l μ := by
    funext μ
    unfold historyVector h u bareMomentumVector
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ha:actualHistoryA ratio order s N p=∑ l,h l^2*vSq (u l) := by
    unfold actualHistoryA
    dsimp only [h,u,M]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold vSq
    simp_rw [mul_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    ring
  rw [hv,ha]
  exact hc

theorem actualHistoryWeight_positive_lower (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(k:ℕ)(hk:k≤N)(p:Momentum)
    (hMass:∑ l:Fin 4→Fin (historyWidth ratio (N-k) N),
      historyFilter ratio order (N-k) N
        (aliasMomentum (historyWidth ratio (N-k) N) p l)^2≤1):
    actualHistoryA ratio order (N-k) N p /
      (1+actualHistoryA ratio order (N-k) N p) ≤ actualHistoryWeight ratio order N k p := by
  have hA:=actualHistoryA_nonneg ratio order (N-k) N p
  have hw:=actualHistoryWeight_nonneg ratio order N hr k p
  have hv:=actualHistoryV_le_A ratio order (N-k) N p hMass
  have hread:=actualHistoryWeight_direct ratio order N hr ho k hk p
  unfold graphScale at hread
  apply (div_le_iff₀ (by linarith : 0<1+actualHistoryA ratio order (N-k) N p)).2
  rw [←hread]
  exact mul_le_mul_of_nonneg_left (by linarith) hw

end OriginalActualFlatGraph
#print axioms OriginalActualFlatGraph.actualAliasVector_Cauchy
#print axioms OriginalActualFlatGraph.actualHistoryA_nonneg
#print axioms OriginalActualFlatGraph.actualHistoryV_le_A
#print axioms OriginalActualFlatGraph.actualHistoryWeight_positive_lower
