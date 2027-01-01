# Exact lowest odd label and native glued map preservation

Companion actual B1 selected 24-column source and U10 LocalExpansion. Pins: LatticeGap/Fields.lean native Raw=FreeAlgebra ℂ Factor, Letter.weight curvature 4+2 ds.length, gluino 3+2 ds.length, rawDim6 excludes constant and is span of words of weight≤6, polyDim adds turn invariance. Label is classical quotient by all smooth field values. LatticeDag/Symmetry.lean par_word, turn_ι, turn_par, par_dim, lpar_mk. LatticeDag/Ordered/Levels.lean Split, exists_glued. Original Fields minimum positive even3/odd7/2. Need literal lowest odd map survives native gluing, not derive arbitrary R.

**Exact proof no odd in Label.dim 6, no EOM.** Take P∈polyDim6. Let B_j=colorBasis j actual native antihermitian generators (i-Pauli: B0=[[0,i],[i,0]], B1=[[0,1],[-1,0]], B2=diag(i,−i)). Each B_j is SU2 by direct unitary and determinant one; use ActualSU2HaarU01.mat_surjective_special then chosen u_j with fundamental=B_j. Literal adjColor(u_j) is diagonal with +1 in j and −1 in the other two axes, by the exact trace definition or conjugation B_j B_a B_j†. Thus K=Id+turn(u_0)+turn(u_1)+turn(u_2) annihilates every individual factor letter of any derivative/spin/curvature type: fixed letter color a sees 1+1−1−1=0. This is an ordinary linear map on Raw, not multiplicative or a general Haar average.

Let A=K∘(Id−par). For any generating word l≠[] with wordWeight≤6, every factor has weight≥3, so length≤2. At length1 K kills the generator, and par_word is ± scalar, hence A(word l)=0. At length2 both factors must be gluino (a curvature would weigh≥4 and total≥7), with no derivatives; both odd and par_word sign +. Thus (Id−par)word=0. Length≥3 impossible. By linear span, A vanishes on rawDim6. For gauge invariant P, each turn(u_j)P=P, and turn_par gives turn(u_j)par P=par P. Thus A(P)=4(P−par P)=0; characteristic zero ⇒ all polyDim6 raw polynomials are even. For V∈Label.dim6 take physical P representative by native definition, lpar_mk then yields lpar V=V. Any additional hypothesis lpar V=−V gives 2V=0 ⇒ V=0. This proves all dim6 labels even, not merely class modulo freeNull. No classification of higher odd fields needed.

**Exact gluing corollary.** Let p be actual OneMap.Split, A_k the actual family of renormalizations up to dimension k/2, R from exists_glued with fam R V=glued (fam∘A) p k V for V∈Label.dim k. V is chosen physical F12Xα of minimal odd weight7. Then p6 V ∈Label.dim6 by Split.mem, and lpar(p6V)=p6(lpar V)=−p6V via Split.par and map_neg. Hence p6V=0. The exact glued_succ recurrence at k=6 gives glued S p 7 V=glued S p 6 (p6V)+S7(V−p6V)=S7 V, all zero terms vanish by linearity. Thus the actual chosen global R satisfies R.ren i N V=(A7.ren i N V) as a Finsupp (take congrArg evaluation i,N on fam equality); no lower-level contribution. B1's a_N^{7/2}c_N coefficient at empty profile derivative is retained exactly, other derivatives zero. **Raw covariance caveat:** use the symmetrized currentRawSym=½Σ_c(Fλ+λF) for this selected A7 raw dictionary, since native reflection reverses free-algebra word order. Its physical polyAt and classical value equal the Fλ convention because curvature is scalar, with no one-spinor internal contact. Do not assert raw equality of currentRawSym and unsymmetrized currentRaw. This also preserves the plain/ordered pair under common chosen Split. The exact selected physical A7 is still the one must construct, not supplied by gluing alone.

## Lean-oriented exact local source (uncompiled)
Use namespace LatticeDag.OneMap and open LatticeGap LatticeDag.Symmetry, import LatticeDag.Ordered.Levels, XuGap.ActualSU2HaarU01, Mathlib.Tactic. Construct explicit u_j with mat_surjective_special and check finite 2×2 unitary/determinant and adjColor formula by fin_cases and norm_num; exact colorBasis definition in ActualFiniteSU2OverlapU01. Then K linear sum, span kernel proof. Smallest source statements and proof skeleton below, no native pass claimed.
~~~lean
namespace LatticeDag.OneMap
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
open scoped BigOperators

def halfTurnsExist : ∀ j : Fin 3, ∃ u : SU2, fundamental u = colorBasis j := by
  intro j
  apply XuGap.ActualSU2HaarU01.mat_surjective_special
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  · fin_cases j <;> norm_num [colorBasis,Matrix.det_fin_two]

noncomputable def halfTurn (j : Fin 3) : SU2 := Classical.choose (halfTurnsExist j)
theorem halfTurn_mat (j : Fin 3) : fundamental (halfTurn j)=colorBasis j := Classical.choose_spec (halfTurnsExist j)

theorem halfTurn_adj (j a b : Fin 3) : adjColor (halfTurn j) a b =
    if a=b then (if a=j then 1 else -1) else 0 := by
  rw [adjColor,halfTurn_mat]
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,show star (Complex.I) = -Complex.I by simp]

def colorCancel : Raw →ₗ[ℂ] Raw := LinearMap.id +
  (∑ j : Fin 3,(turn (halfTurn j)).toLinearMap)
theorem colorCancel_single (p : Factor) : colorCancel (FreeAlgebra.ι ℂ p)=0 := by
  simp only [colorCancel,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.sum_apply,AlgHom.toLinearMap_apply,turn_ι,halfTurn_adj,
    Fin.sum_univ_three]
  obtain ⟨l,a⟩ := p
  fin_cases a <;> simp <;> abel

def lowOddCancel : Raw →ₗ[ℂ] Raw := colorCancel.comp (LinearMap.id - par.toLinearMap)

theorem weight_lb (p : Factor) : 3 ≤ p.1.weight := by cases p.1 <;> simp [Letter.weight]
theorem wordWeight_lb (l : List Factor) : 3*l.length ≤ wordWeight l := by
  induction l with
  | nil => simp [wordWeight]
  | cons p l ih =>
    simp only [wordWeight,List.map_cons,List.sum_cons,List.length_cons] at *
    have hp := weight_lb p
    omega
-- Prove rawDim6 ≤ ker lowOddCancel by Submodule.span_le, with the two
-- cases l=[p] and l=[p,q] from wordWeight_lb. For singleton use
-- par_word and colorCancel_single. For double, both must be gluino:
-- obtain ⟨⟨ds,ρ,σ⟩|⟨ds,α⟩,a⟩ := p; similarly q; simp [wordWeight,
-- Letter.weight] at hw; omega in curvature cases, then parity sign +.
~~~
The finite turn matrices may require exact Mathlib membership theorem syntax adjustment; actual mathematical check is direct. Remaining native proofs use rawDim ≤ kernel and four-gauge invariance, then lpar_mk/sharp gluing. A useful completely small downstream statement assuming mathematically established dim6_even is below; existing native exists_glued exact recurrence already available.
~~~lean
theorem minimumOdd_preserve_glued {tr : Trajectory}
    {p : ℕ → Label →ₗ[ℂ] Label} (hp : Split p)
    (S : ℕ → Label →ₗ[ℂ] Fam)
    (dim6_even : ∀ V ∈ Label.dim 6, lpar V=V)
    {V : Label} (hV : lpar V = -V) : glued S p 7 V = S 7 V := by
  have h6 : p 6 V=0 := by
    have he := dim6_even _ (hp.mem 6 V)
    have ho : lpar (p 6 V) = -p 6 V := by rw [←hp.par,hV,map_neg]
    have hh : p 6 V = -p 6 V := he.symm.trans ho
    have ht : (2:ℂ) • p 6 V = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  rw [show 7=6+1 by rfl,glued_succ,h6,map_zero,sub_zero,zero_add]
~~~
The above source is uncompiled and no score. Every mathematical identity uses actual color invariants, no low classical EOM/freeNull shortcut.
## Complete raw-span and quotient Lean source candidate (no placeholder)
~~~lean
-- continuation of the exact definitions above, in same namespace
 theorem lowOddCancel_word (l : List Factor) (h0 : l ≠ []) (hw : wordWeight l ≤ 6) :
    lowOddCancel (word l) = 0 := by
  have hlen : l.length ≤ 2 := by have h := wordWeight_lb l; omega
  cases l with
  | nil => contradiction
  | cons p l =>
    cases l with
    | nil =>
      have hsingle : word [p] = FreeAlgebra.ι ℂ p := by simp [word]
      simp only [lowOddCancel,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        AlgHom.toLinearMap_apply,par_word,map_sub,map_smul,hsingle,colorCancel_single,
        smul_zero,sub_zero]
    | cons q l =>
      have hl : l=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst l
      have hp : Exchange.isGluino p = true := by
        obtain ⟨⟨ds,ρ,σ⟩|⟨ds,α⟩,a⟩ := p
        · have hq := weight_lb q
          simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
            Letter.weight] at hw
          omega
        · rfl
      have hq : Exchange.isGluino q = true := by
        obtain ⟨⟨ds,ρ,σ⟩|⟨ds,α⟩,a⟩ := q
        · have hp0 := weight_lb p
          simp only [wordWeight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
            Letter.weight] at hw
          omega
        · rfl
      simp only [lowOddCancel,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
        AlgHom.toLinearMap_apply,par_word,List.countP_cons,hp,hq,List.countP_nil]
      norm_num
 theorem rawDim6_le_lowOddCancel : rawDim 6 ≤ LinearMap.ker lowOddCancel := by
  apply Submodule.span_le.mpr
  rintro P ⟨l,h0,hw,rfl⟩
  exact LinearMap.mem_ker.mpr (lowOddCancel_word l h0 hw)
 theorem cancel_invariant (P : Raw) (h : ∀ u,turn u P = P) :
    colorCancel P=(4:ℂ) • P := by
  simp only [colorCancel,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.sum_apply,AlgHom.toLinearMap_apply,Fin.sum_univ_three,h]
  module
 theorem rawDim6_even {P : Raw} (hP : P ∈ polyDim 6) : par P=P := by
  have hz : lowOddCancel P=0 := LinearMap.mem_ker.mp (rawDim6_le_lowOddCancel hP.1)
  have hpar : ∀ u,turn u (par P)=par P := by intro u; rw [turn_par,hP.2 u]
  have hz' : (4:ℂ) • (P-par P)=0 := by
    rw [smul_sub]
    simpa only [lowOddCancel,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      AlgHom.toLinearMap_apply,map_sub,cancel_invariant P hP.2,cancel_invariant (par P) hpar] using hz
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left (by norm_num))).symm
 theorem labelDim6_even : ∀ V ∈ Label.dim 6,lpar V=V := by
  rintro V ⟨P,hP,e⟩
  apply Subtype.ext
  rw [lpar_mk V P e.symm,rawDim6_even hP,e]
~~~
This proof is complete mathematical source, exact old definitions; syntax may require replacing simp on List.countP_cons by simp [Exchange.isGluino] and actual Nat arithmetic (countP returns Bool predicate). No new hypothesis on color averaging, only preceding direct finite half-turn checks. If Lean cases on p in local h proof affects q, use hq lower before pattern substitution; actual hweight is wordWeight [p,q]≤6. Native import graph can be old exact target or 4.32 portable donor, no replay yet.

## Parity oddness of the actual selected Fλ label and covariance scope

The chosen V=mkQ(currentRawSym q) in labelsUpTo7 gives lpar V=−V directly via Symmetry.lpar_mk and par_word on each two-factor monomial: curvature even, gluino odd, either order, exactly one odd. CurrentRawSym gauge invariant by actual adjoint orthogonality per color contraction, already B7 current_invariant and the reversed-order analogue. It agrees with unsymmetrized choice in the Classical quotient since Smooth.factor of curvature is scalar in exterior algebra and commutes with one spinor generator, so their difference lies in every kernel defining classicalZero. It agrees under each native polyAt at finite links for the same reason factorAt curvature is algebraMap scalar; physical powers multiply commutatively. Reflection raw exactness requires sym output as B1 notes; at lowest odd weight no scalar/derivative correction and no hidden EOM. This verifies hV of minimumOdd_preserve_glued for the actual concrete label without presupposing an abstract grading of a selected continuum sector. Higher fields/other parity not claimed.

## Independent exact finite color check and small replay candidate

Executed exact SymPy (no float): for j=0,1,2 unitary B_j†B_j=I, det=1; literal R_ab=−Tr(B_a B_j B_b B_j†)/2 gives respectively diag(1,−1,−1), diag(−1,1,−1), diag(−1,−1,1). Sum I+R0+R1+R2=0 exact. This checks all 27 coefficients and half-turn source signs, not native proof. Small Mathlib-only replay candidate for actual same literal matrices (could be imported/reindexed into U01 exact definitions using rfl):
~~~lean
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace ActualOldColorHalfTurns
open Complex Matrix
open scoped Matrix BigOperators
noncomputable section
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
def B : Fin 3 → Mat2 := ![!![0,I;I,0], !![0,1;-1,0], !![I,0;0,-I]]
def adj (j a b : Fin 3) : ℝ := -(1/2:ℝ) *
  (Matrix.trace (B a * B j * B b * star (B j))).re
theorem unit (j : Fin 3) : (B j)ᴴ * B j = 1 := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply]
theorem det_one (j : Fin 3) : (B j).det=1 := by
  fin_cases j <;> norm_num [B,Matrix.det_fin_two]
theorem adj_diag (j a b : Fin 3) : adj j a b = if a=b then if a=j then 1 else -1 else 0 := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [adj,B,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
theorem cancel (a b : Fin 3) : (if a=b then (1:ℝ) else 0)+(∑ j:Fin 3,adj j a b)=0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three,adj_diag]
end
end ActualOldColorHalfTurns
#print axioms ActualOldColorHalfTurns.unit
#print axioms ActualOldColorHalfTurns.det_one
#print axioms ActualOldColorHalfTurns.adj_diag
#print axioms ActualOldColorHalfTurns.cancel
~~~
Exact source candidate unreplayed; if norm_num on complex star fails, unfold star_matrix/conjTranspose and simp Complex.conj_I before norm_num, using only actual literal entries. This is a minimal producer for three physical half turns, not a source assumed arbitrary rotation. Native no-odd raw-span proof uses only these and exact Symmetry turnover. No native pass or score.

## Explicit permissible A7 extension to all labels

Native IsRen requires a total linear map on Label, not just new grade. Use existing reflection/parity commuting Split p: O(V)=½(p7V−lpar(p7V)) lies in odd Label.dim7; O=id on that old minimal odd component and O=0 for V∈Label.dim≤6 (proved dim6 even and Split.mem/id). O commutes with reflections as anti-linear maps because coefficient ½ real and actual lpar commutes; also parity. Compose O with actual odd 24-dimensional label basis inverse Q (B1 physical dictionary) and prescribed normalized numerical inverse Z_{i,N}; return literal Finsupp.single [] Σ_{q} (Z Q O(V))_q currentRawSym_q. This is an exact per-cutoff linear map Label→Fam. Good tr n: n≤6 zero by O; n≥7 true weight7 (no other derivative) and actual uniform i,N selected coefficient subpower a_N^{-ε}. For a_N≤1 eventually this implies required bound a_N^{-ε−(n−7)/2}; finite early N absorbed into coefficient constants since a_N depends N only, positive and actual original bounds uniform i. No arbitrary high label polynomial beyond chosen extension. Actual reflection-compatible Z and Q plus sym raw representative ensure Covariant (A7) after IsRen.exists_ren. A7 only needs to be right on new odd complement; older even at this level may be zero because existing gluing uses their actual lower A_k. This is a permissible actual extension on the selected family, not a claim of constructing full Notes or all A_k. On actual V minimal odd, fam A7 V has the exact physical B1 coefficients, and previous p6 zero gives global fam R V identically. Note that if physical family selected used a different compatible split, repeat O with that actual split; the p6 zero conclusion is independent of its choice.

## Plain and ordered on a common split, preserving explicit low identity

Native exists_levels returns existence of parts W for a common split but hides actual split in its final statement. To ensure literal lowest-odd R and R' registration, use the same proof's initial construction explicitly: obtain p with Split p once, call exists_glued hp A hA and exists_glued hp B hB independently on that p; retain both returned exact equalities eR,eR'. Then for every V∈Label.dim7 with lpar V=−V, minimumOdd_preserve_glued (with labelDim6_even) gives exact fam R V=fam (A 7) V and fam R' V=fam (B 7) V. This stronger result chooses a common actual split and both native representatives; no claim for a previously arbitrary R supplied only through exists_levels final existential. Existing exists_levels completeness/all-fields and shared parts proof may be repeated on these same witnesses (the original proof already starts with exactly these two calls), so preserving low identity is compatible with the full later construction. Small source-only theorem:
~~~lean
theorem exists_glued_pair_minimumOdd {tr : Trajectory}
    (A B : ℕ → Renormalization tr)
    (hA : ∀ k,Covariant (A k)) (hB : ∀ k,Covariant (B k)) :
    ∃ R R' : Renormalization tr, Covariant R ∧ Covariant R' ∧
      ∀ V∈Label.dim 7, lpar V = -V →
        fam R V=fam (A 7) V ∧ fam R' V=fam (B 7) V := by
  obtain ⟨p,hp⟩ := exists_split
  obtain ⟨R,cR,eR⟩ := exists_glued hp A hA
  obtain ⟨R',cR',eR'⟩ := exists_glued hp B hB
  refine ⟨R,R',cR,cR',?_⟩
  intro V hdim hV
  exact ⟨(eR 7 V hdim).trans (minimumOdd_preserve_glued hp _ labelDim6_even hV),
    (eR' 7 V hdim).trans (minimumOdd_preserve_glued hp _ labelDim6_even hV)⟩
~~~
Uncompiled. Physical plain=A7Sym and ordered=B7Sym coincide on chosen one-spinor separated physical source after evaluation, not necessarily arbitrary raw high-order families. No score.

## Critical native reuse (found 07:28 UTC)

Prior exact native LatticeGap/Checks/Color.lean already defines LatticeGap.halfTurn_exists, halfTurn, adj_halfTurn with precisely the diagonal matrix needed. It also proves adj_orthogonal and adj_rotR explicit quaternion expression. Thus do NOT duplicate halfTurn_exists, halfTurn, halfTurn_adj or separate Mathlib-only color finite proofs above; those source candidates are superseded by importing LatticeGap.Checks.Color and using actual LatticeGap.adj_halfTurn in colorCancel_single. No current replay inferred; historical native source exact. Earliest new native proof is K∘(Id−par) linear span on actual Raw and gluing. B1 and root informed. This also supplies actual quarter-turn coordinate source via adj_rotR and explicit SU2 unit matrix constructor, when proving rank-two invariant block. 

## Definitive smaller native candidate using exact MassLift historical donor

Supersedes custom half-turn and lowOddCancel code above. Exact old main n1/research/mass_gap_d01_residual_plus_transfer_20261230/Averaging.lean already has MassLift.four, four_invariant, four_singleton, minimal, and agree_four proof splitting rawDim6 precisely. Import MassLift.Averaging and LatticeDag.Ordered.Levels (the latter also imports native Symmetry). Copy the same generator arithmetic and use native par_word. Exact Cycle.lean provides MassLift.equal_color and advance for B1's 24 basis, so no new quaternion computations needed.
~~~lean
import MassLift.Averaging
import LatticeDag.Ordered.Levels
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeDag.OneMap

theorem four_par_raw6 {P : Raw} (hp : P ∈ rawDim 6) :
    MassLift.four (par P) = MassLift.four P := by
  unfold rawDim at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => simp only [map_add,hi,hj]
  | smul _ _ _ hi => simp only [map_smul,hi]
  | mem x hx =>
    obtain ⟨w,hw,hn,rfl⟩ := hx
    match w,hw,hn with
    | [(x,a)], _, _ =>
      rw [par_word,map_smul,MassLift.four_singleton,smul_zero]
    | (x,a)::(y,b)::l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight,List.map_cons,List.sum_cons] at hn
      have he : l=[] := List.length_eq_zero_iff.1
        ((length_le_weight l).trans (by unfold wordWeight; omega) |>.antisymm (Nat.zero_le _))
      obtain ⟨α,rfl⟩ := MassLift.minimal x (by omega)
      obtain ⟨β,rfl⟩ := MassLift.minimal y (by omega)
      rw [he,par_word]
      simp [Exchange.isGluino]

theorem rawDim6_even_actual {P : Raw} (hP : P ∈ polyDim 6) : par P=P := by
  have h := four_par_raw6 hP.1
  rw [MassLift.four_invariant (par_dim hP),MassLift.four_invariant hP] at h
  exact (smul_right_injective Raw (by norm_num : (4:ℂ) ≠ 0)) h

theorem labelDim6_even_actual : ∀ V∈Label.dim 6,lpar V=V := by
  rintro V ⟨P,hP,e⟩
  apply Subtype.ext
  rw [lpar_mk V P e.symm,rawDim6_even_actual hP,e]

theorem minimumOdd_preserve_glued_actual {p : ℕ → Label →ₗ[ℂ] Label}
    (hp : Split p) (S : ℕ → Label →ₗ[ℂ] Fam)
    {V : Label} (hV : lpar V = -V) : glued S p 7 V = S 7 V := by
  have h6 : p 6 V=0 := by
    have he := labelDim6_even_actual _ (hp.mem 6 V)
    have ho : lpar (p 6 V) = -p 6 V := by rw [←hp.par,hV,map_neg]
    have hh : p 6 V = -p 6 V := he.symm.trans ho
    have ht : (2:ℂ) • p 6 V = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  rw [show 7=6+1 by rfl,glued_succ,h6,map_zero,sub_zero,zero_add]
end LatticeDag.OneMap
#print axioms LatticeDag.OneMap.four_par_raw6
#print axioms LatticeDag.OneMap.rawDim6_even_actual
#print axioms LatticeDag.OneMap.labelDim6_even_actual
#print axioms LatticeDag.OneMap.minimumOdd_preserve_glued_actual
~~~
This is complete source candidate but unreplayed (old exact donor path imports may need pinned overlay). Only potential syntactic issues: simp on parity word two gluinos uses List.countP_cons and negative-one square; if simp does not close, explicitly norm_num on list count; map_zero under four; match patterns exactly from historical agree_four. The singleton rw hits both four terms (rw can rewrite all occurrences), if no goals left remove redundant smul_zero. No source replay claim. Root can now avoid all duplicate finite color and deep free reference compiles.
