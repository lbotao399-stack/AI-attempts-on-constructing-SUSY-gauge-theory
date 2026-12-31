# Concrete old current pair: actual observing-start coefficient, packing mask and exact two-term native read

Original single-grid all-AP physical law; no doubled target/#2376. Companion PR2368-actual-bounded-deficit-fixed-cell-volume-RP-midpoint-EnergyNonneg-source-dec31 §§8–12, and PR2368-actual-original-paired-history-prefix-feedback-source-dec31 (actual U_j prefix Feedback and high unmarked Packed). Exact original ScheduleProducts(6),(7),(8),(9),(10), source blob6e9b4c707fe61b3e652d119cd70eb058fc749b41; Startup(1), Reset(1), Density(1), original GramBuffer(1), ScheduleReflection(10)–(14). Native mass_gap_u05_paired_words_20261230 {StartPair,Expansion,Monomial,OpWord,FixedEstimates,Gas,Packing,Charge}. B1 concrete filled sixteen separate. No native full producer or replay.

## 1. Fixed original physical pair, no hidden extra mark

Take same original gauge-invariant lowest odd clover×one spinor F12·Xα label as B1, actual fixed level-zero reference. Two compact smooth profiles in opposite strict halves around old plane q∈(ℤ+1/2)a₀, fixed positive gap from both planes. First physical word is reflected label/profile in original Θ field-order, second true positive word. Full raw pair on each cutoff has one raw spinor at each original root, disjoint root profiles ⇒ mixed contact zero. Thus physical rawA for ordered pair and original whole centered/contact word agree in Berezin evaluation (contact site-local). Each singleton odd scalar shift zero by parity. All multivariate diagonal lifts and Wloc12 vanish on two separated supports including derivatives. Pair w12=7/2+7/2−4=3 original weight formula. No independently re-fitted columns or changed vacuum.

At observing s, microscopic start N and retained start t use same unmarked *physical* integration. True evaluated singleton H_i and mixed connected H12. For I={1,2}, evaluated mixed bare start zero and actual recurrence T_l G_{l+1}(12)+[N_l(J1,J2)]12, no projection/local lift. Every W_l(12) emitted once, numerical scalar, not fed back into G. Include Σ_{l≥s}(W_l−Wloc_l)(12) in actual observed H12, latter zero, s=0 physical-only. ScheduleProducts(6) value and difference ω_s=M_{s,t−1}^{−1/20}; (9),(10) sum W12 with actual cross cover. Fixed s,d and fixed profiles: true held absolute coefficient bound C and difference Cω_s, independent t,N after fixed s. Physical V_s fixed. Actual generated coefficient suppliers named, not inferred from final normalized scalar.

## 2. Low-start packing mask: cannot multiply into already closed unmarked gas

Startup(1) regular R=sum entries with their good indicators; P=sum disjoint exceptional supports X, nonempty J⊆X, product K and open tests X\\J, union J exactly D(U) actual flags. Reset(1) full coverage. Marked observed arrays same regular/exceptional alternatives with nonempty label subsets. At degree≤2 actual terms are one I=12 entry or product of two singleton entries with true joint packing compatibility and final D(U) test. Multiplying marked gas externally into already closed unmarked gas would omit cases where marked exceptional supports supply required flags.

Instead actual finite mask bank m=(B,F), B⊆sites used by selected exceptional supports, F⊆B accumulated flags. At fixed s,d finite. Build common unmarked partial ket using all partial compatible exceptional unmarked packings with original predicates, each coordinate records (union X,union J), before total F=D(U). Original norm-one repaired reference Ψ_{P*}(w) on same held argument, graph+regular exponent and actual unmarked scalar applied once, compensate exp(−u_s). In canonical Φ coordinates Ψ_{P*} actual same repaired wedge; Ω+ final bra. Carrier X_s=finite product of exterior Hilbert E_s over masks, sup norm (or ℓ¹). Common partial ket norm≤original unrestricted absolute packing exponential, not normalized last bra. Divide ket by actual exp(−u_s)ZA once, positive at fixed observing s,d from ScheduleReflection(10). p actual reference probability (plus normalized retained draws when applicable), not interacting gauge weight. Then shared k(w) bounded C_{d,s} independent t,N.

For each actual marked record at s, operator on mask carrier: regular or scalar multiplier acts with mask unchanged (no gas occupation); exceptional (X,J) multiplies by actual projected exterior coefficient and open test X\\J only if B∩X=∅, new mask (B∪X,F∪J). Original branch predicates and full physical IDs retained. Sum actual records with exact subset I gives C_I(w). For a single exceptional transition the prior mask is recovered by subtract X and J, since F⊆B; so op norm no greater than coefficient multiplier (both sup and ℓ¹; even loose finite mask count harmless fixed s,d). Actual per-root absolute coefficient bounds give operator norm and difference; W12 scalar included once in C12 with identity transition; singleton W odd zero. Regular terms require no disjoint-support gas test, but their own good indicators kept.

Final bra V(w)=Σ_{m:F(m)=D(U)} <Ω+,v_m>, norm≤#masks for sup or≤1 for ℓ¹. Every legal full marked/unmarked packing restricts uniquely to unmarked partial packing plus marked subset components. Conversely actual available marked masks extend compatible partial packings to exactly legal full packing; final flag test essential. Summing all distinct packings into same mask coordinate is linear, no deduplication. Unmarked even projected-excitation multipliers commute with marked exterior multipliers; correct source-order signs only between odd marked blocks. E_{P_*} particles/holes relative to true orthogonal P_* all anticommute because P_*(1−P_*)=0. This is actual coefficient multiplication, NOT raw CAR central commutation.

Source term η1 H1 η2 H2 = −η1η2 H1 H2 for odd sources/operators. Reverse term same on legal masks (odd H2H1=−H1H2, identical compatibility and union). Factor1/2! leaves −H1H2. Connected +H12. Physical ScheduleReflection(14) A_i=iH_i, total A12=H12^full, hence literal physical normalized read V[(C12−C1 C2)k]. Same on both starts, no second phase or repeated denominator. Right column acts first, then left, correct opWord order.

## 3. Small typed mask injection leaf

```lean
import Mathlib
noncomputable section
namespace ActualOriginalPair
variable {S : Type*} [DecidableEq S]
abbrev Mask (S : Type*) [DecidableEq S] :=
  {m : Finset S × Finset S // m.2 ⊆ m.1}
def addMask (X J : Finset S) (hJ : J ⊆ X) (m : Mask S) : Mask S :=
  ⟨(m.val.1 ∪ X,m.val.2 ∪ J),Finset.union_subset_union m.property hJ⟩
theorem addMask_inj {X J : Finset S} (hJ : J ⊆ X)
    {m n : Mask S} (hm : Disjoint m.val.1 X) (hn : Disjoint n.val.1 X)
    (h : addMask X J hJ m = addMask X J hJ n) : m = n := by
  apply Subtype.ext
  apply Prod.ext
  · have h' : m.val.1 ∪ X = n.val.1 ∪ X := congrArg (fun k : Mask S => k.val.1) h
    ext a
    by_cases ha : a ∈ X
    · have hm' : a ∉ m.val.1 := fun hh => Finset.disjoint_left.mp hm hh ha
      have hn' : a ∉ n.val.1 := fun hh => Finset.disjoint_left.mp hn hh ha
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using eq
  · have h' : m.val.2 ∪ J = n.val.2 ∪ J := congrArg (fun k : Mask S => k.val.2) h
    ext a
    by_cases ha : a ∈ J
    · have hm' : a ∉ m.val.2 := fun hh =>
        Finset.disjoint_left.mp hm (m.property hh) (hJ ha)
      have hn' : a ∉ n.val.2 := fun hh =>
        Finset.disjoint_left.mp hn (n.property hh) (hJ ha)
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using eq
end ActualOriginalPair
end
```
Unreplayed tactic syntax, congrArg Prop equality may need Eq.to_iff. Actual original support masks on single-grid physical observer sites; true original flag subset and disjoint support, not support equality across different charts.

## 4. Exact two-term native StartPair roster, quantitative prices

Native J=Fin2, S=Fin3. j=0 list [2] literal C12, bra +V; j=1 list [0,1] literal left/right C1,C2, bra −V. first/next from completed physical/retained C_I(w). Completed per-record coefficients integrated & absolutely summed first, finite actual mask-state operator at fixed s,d, no finite path truncation equality. Measurability by finite operator coordinates, actual Borel tests and absolute sums. List length≤2, price sum=2‖V‖, shared ket≤C, exact start identities normalize solely by Z=denominatorA. Increase B once depending s,d and fixed profiles, not t,N; Within B (B ω_s) first(w,i) next(w,i) from original per-root Products(6), scalar (9),(10), shared mask-state transitions. StartPair.bound yields finite physical raw relative error startBound B 2 × ω_s. Actual chronological integrated coefficient source and identity still named.

```lean
import PairedWords.StartPair
noncomputable section
namespace PairedWords
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
def actualOldPairLists : Fin 2 → List (Fin 3) :=
  fun j => if j.val=0 then [2] else [0,1]
def actualOldPairBras (V : X →L[ℂ] ℂ) : Fin 2 → X →L[ℂ] ℂ :=
  fun j => if j.val=0 then V else -V
theorem actualOldPairRead
    (A : Fin 3 → Column X) (V : X →L[ℂ] ℂ) (x : X) :
    coefficient actualOldPairLists (actualOldPairBras V) A x =
    V (A 2 x) - V (A 0 (A 1 x)) := by
  simp [coefficient,Fin.sum_univ_two,actualOldPairLists,actualOldPairBras,
    termValue,opWord,sub_eq_add_neg]
theorem actualOldPairDegree (j : Fin 2) :
    (actualOldPairLists j).length ≤ 2 := by
  fin_cases j <;> decide
theorem actualOldPairPrice (V : X →L[ℂ] ℂ) :
    ∑ j, ‖actualOldPairBras V j‖ = 2 * ‖V‖ := by
  simp [Fin.sum_univ_two,actualOldPairBras,two_mul]
end PairedWords
end
```

No replay. This is exact two odd mark signed roster after actual source-to-field convention. Not assuming two-state factorization of physical law. Earliest supplier actual complete C_I finite masked operators and their absolute value/difference from true generated coefficient source. FilledAccount counts only nonempty mark subsets, cannot certify unmarked Packed as a fake empty mark. High LevelData t use source-free actual E,K,graph/compensated scalar and common repaired reference Ψ_{P*}, complete original packing F with D coverage; per-activity a_i,d_i from actual value/derivative bank, b_i=a_i+d_i → Charge U_t, root sum ≤C_{d,t}, exp estimate, Exhausted. Its actual pre-transfer physical insertion at t is directly one common complete retained disjoint source pair on genuine unmarked ket, not above s-level generated mask operators. No native complete actual history/score.
