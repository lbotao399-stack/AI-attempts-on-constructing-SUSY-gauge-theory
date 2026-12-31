# Concrete actual filled word: sixteen one-slot odd currents, chronological Sources/Account

Original #1766 exact main c6ef42e004d3ab0d632724a3c6b106969bd4adca files fetched: FilledLeafSources e1e0b5698db47427515de526f9b7e218cc54efab; FilledDerive f715c06ad1d743c01034b73b2cf4861098be6c4b; FilledGenerate 747722ae074e4bb969df8fe1ddcf10874646949d; FilledTree 18fa5af731a062d4041296daf23abdf459c8c823; FilledSheet 6eb77b3449ce5f89dbce801a207b91e339103f7e; FilledSource 7508a7a314852a3a15c919c595dda6e5d679aa01; FilledWalk e8fedfb12ea6d467c6e2e823c8e97f7c85f9f55c; FilledAccount 171fd6b7db5ddf0733c5c8897ceb431a9dfd33e4; FilledTickets a8426f6446027e10c1da9033d544ad12c0729992; FilledConstruct 21202b1d1bb9d5b1d47ffb7e112c0e4d525a03e7; FilledAction 02b7f892cc404e297796cc4c94a2145dddd90566; FilledLeafWord 1ab226f70bc11d072341d9a5a78b0f999daaf28c. Original ScheduleProducts6e9b4c707fe61b3e652d119cd70eb058fc749b41 §§1–5, Limits6cb1cb… §3 exact. Companion U10 /agent_notes/lattice/ActualFilled-LocalExpansion-terminal-ordered-actions-source-dec31.md and ActualFilled-Fock-form-and-slot-action-norm-source-dec31.md. Existing B1 actual route sender support, full physical choice lift, exact local scalar, distinct seed/rare root price, root-to-hit source, complete canonical read. No native replay.

## 1. One concrete physical filled word

Choose selected physical period d=3^i and cell side ℓ=d/2 (allowed original Limits §3 q=1, k=i). H=1, sixteen cells indexed by c∈{0,1}^4. Choose i large enough for fixed observer level t and margins ℓ>4 max(δ0,B_t a_t). In each cell put one normalized smooth bump f_c (fixed unit C^{D+1} profile supported strict margin, translated center) and the SAME fixed actual original lowest odd label representing F_12·X_α (one fixed spin α; gauge invariant curvature-spinor, weight Δ=7/2). Order cells lexicographically; original word length k=16, g=p=1 group per cell and one label per group. Distinct occurrence names Fin16 even though Label identical. Exact physical source CurrentComparison(1): lowest odd raw basis is only twenty-four clover×undifferentiated one-spinor stencils. Actual raw inverse R.ren thus one clover and ONE raw fermion at original root, no lower positive field or derivative; its coefficient map is prescribed same original generated reference, not re-fit after seeing word. At each cutoff each physical shifted field has only one raw fermionic row. Distinct cell root profiles separated, cross fine contact C zero (original physical minus-charge centered order), so ordered wordO and plain wordInt agree on this concrete word at exact finite Berezin value. This uses actual one-spinor low dictionary and disjoint physical roots, not FreeAlgebra anticommutation. Whole odd-label conversion (−1)^{16·15/2}=+1, but retain genuine ordering through all steps. Odd singleton W_l and z scalar zero by parity; every multi-label set is across distinct cells, so starting diagonal stencil and all its scalar/field local counterterms vanish on evaluated profiles. Thus actual Product(5) evaluated chronology on all nonempty subsets has singleton original column and only cross linear/nonlinear increments; no projection/counterterm for cross subsets. At N only singleton entries. The native LocalExpansion wordInt version can be used for this word after exact contact-zero and R/z source identity; full all-word ordered port still separate.

For concrete word p=1, original δ=1/40, κ=max(7/2−4,0)+4δ=1/10. Use native Scale S.d_l=log M0,l; S.T_l=C_{J_{l+1}}L_{l+1} with strict extra reserve, S.P_l actual original scale polynomial enlarged for fixed maximum 16 (this concrete word only; broad arbitrary-many needs aggregate uniform source). Original V_l=d⁴a0^{-4} exp(4 d_l); cells=16, B.v=(ℓ/a0)^4, B.t=t. B.k≥1, hG and hC etc chosen before N. B.M≥0 (rem empty, may be zero for this word). Original Onset/Plan choose radius on these exact parameters; no change to physical fit.

## 2. Literal Sheet records, singleton oneSet, bare start, Walk

For each stage l from actual original Product(5), keep actual integrated connected marked entries G_l(I) and distinct newly emitted scalar W_l(I), before taking absolute values, indexed by literal numbered chosen component/history entry key and output monomial/closed scalar root. The chosen route source previously derived constructs these coefficients as actual same selected component integrals, not independent normalizations. IDs keep actual B raw member set/K/optional variant/old numbered copies, selected Wick route and postgraph path occurrence support, original ancestor mark subsets, actual output anchor and distinct emission level/kind. If countable path truncation is used, keep full selected chart (window covariance, reference, instructions) and true branch path support; integrated signed coefficients may be collected on identical complete support only. Distinct literal occurrence IDs with equal numeric coefficient remain distinct. Coefficients depend on actual terminal/held arguments and same physical original source; numerical complex value is not the Entry.cost. Entry.cost is the actual positive absolute/profile/operator bound at letter radius and normalized derivative convention BEFORE multiplying cover exponent and label radius. Input price r^|I| exp(2n) cost, output price r^|I| exp(4n) cost.

With one label per group, localSet at actual root o = entries with owner root o and |I|=1; crossSet = same with |I|≥2. No empty marked entry in either. Each original record root is unique actual placement; no disjoint support assumption. W_l emits once (mixed scalar ticket) and is not fed into next G; keeping in positive D' input budget only enlarges, actual generated source never chooses emitted scalar as live inherited G. Bare crossSet_N empty because evaluated diagonal starting expressions vanish; singleton odd scalar absent. Source exact native candidate for concrete Fin16 labels:
```lean
import XuGap.FilledLeafSources

noncomputable section
open XuGap.Filled
open scoped Classical
namespace XuGap.Filled.ActualConcreteOddSixteen432

def cellBits (j:Fin 16)(i:Fin 4):Fin 2 :=
  ⟨(j.val / 2^i.val) % 2, Nat.mod_lt _ (by decide)⟩

theorem cellBits_injective : Function.Injective cellBits := by decide

def singleCellCode (n:ℕ)(j:Fin 16):BoxCode 2 1 1 n :=
  ((fun i=>⟨(cellBits j i).val, by
    have h: (cellBits j i).val < 2 := (cellBits j i).isLt
    omega⟩),0,{0})

theorem singleCellCode_inj (n:ℕ):Function.Injective (singleCellCode n):=by
  intro a b h
  apply cellBits_injective
  funext i
  apply Fin.ext
  exact congrArg (fun z:BoxCode 2 1 1 n=>(z.1 i).val) h

/-- Only distinct original singleton sets counted, not multiplicity IDs. -/
def singletonChoicesCode (n:ℕ)(s:Finset (Finset (Fin 16)))
    (h:∀I∈s,I.card=1): ↥s ↪ BoxCode 2 1 1 n := by
  classical
  let rep:↥s→Fin 16:=fun I=>Classical.choose (Finset.card_eq_one.mp (h I.val I.property))
  refine ⟨fun I=>singleCellCode n (rep I),?_⟩
  intro a b he
  have hab:rep a=rep b:=singleCellCode_inj n he
  apply Subtype.ext
  exact (Classical.choose_spec (Finset.card_eq_one.mp (h a.val a.property))).trans
    ((congrArg (fun j:Fin 16=>({j}:Finset (Fin 16))) hab).trans
      (Classical.choose_spec (Finset.card_eq_one.mp (h b.val b.property))).symm)

/-- Direct sheet from actual existing literal stage record type.
The data supplied here MUST be actual record fields described above;
this adapter itself makes no analytic claim. -/
def concreteSheet (Root Id:Type)(recordRoot:Id→Root)
    (labels:Id→Finset (Fin 16))(cover:Id→ℕ)(cost:Id→ℝ)
    (hcost:∀i,0≤cost i):Sheet (Fin 16) where
  root:=Root
  index:=Id
  x:=fun i=>⟨labels i,cover i,cost i,hcost i⟩
  localSet:=fun o=>{i | recordRoot i=o ∧ (labels i).card=1}
  crossSet:=fun o=>{i | recordRoot i=o ∧ 2≤(labels i).card}

theorem concreteSheet_start (Root Id:Type)(recordRoot:Id→Root)
    (labels:Id→Finset (Fin 16))(cover:Id→ℕ)(cost:Id→ℝ)
    (hcost:∀i,0≤cost i)(hbare:∀i,(labels i).card≤1):
    ∀o,(concreteSheet Root Id recordRoot labels cover cost hcost).crossSet o=∅:=by
  intro o
  ext i
  constructor
  · intro hi
    exact False.elim (by
      have h:2≤(labels i).card:=hi.2
      have h' := hbare i
      omega)
  · simp

/-- Literal cell count small, fixed original order; actual Products(6)
extra output cover exponent three is the raw inequality below. -/
def concreteGeometry (S:Scale)(G:ℝ)
    (hG:boxBudget 2 1 1≤G)(hp:1≤S.p)
    (hκ:S.κ=max ((7:ℝ)/2-4) 0+4*S.δ):Geometry S G:=
  ⟨2,1,1,7/2,by simpa using hp,hG,hκ⟩

theorem concreteOneSet {S:Scale}{G C:ℝ}{ι:Type}
    (hG:boxBudget 2 1 1≤G)(hp:1≤S.p)
    (hκ:S.κ=max ((7:ℝ)/2-4) 0+4*S.δ)
    (l:ℕ)(s:Finset ι)(x:ι→Entry (Fin 16))
    (hLocal:∀i∈s,(x i).labels.card=1)
    (hRaw:∀n I,I∈choices s x n→
      ∑i∈onShell s x n with (x i).labels=I, price 1 3 (x i) ≤
        C*Real.exp (((7:ℝ)/2-4+S.δ)*S.d l)):
    oneSet (concreteGeometry S G hG hp hκ) l C s x:=by
  classical
  have hChoice:∀n I,I∈choices s x n→I.card=1:=by
    intro n I hI
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hI
    exact hLocal i (Finset.mem_filter.mp hi).1
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact Finset.card_pos.mp (by rw [hLocal i hi]; decide)
  · intro n
    exact ⟨singletonChoicesCode n (choices s x n) (hChoice n)⟩
  · intro n I hI
    refine ⟨7/2,?_,?_⟩
    · rw [hChoice n I hI]
      norm_num [concreteGeometry]
    · have hc:=hRaw n I hI
      rw [hChoice n I hI]
      simpa [concreteGeometry] using hc

/-- Exactly one position per physical cell-group. -/
def groupsOfSet (I:Finset (Fin 16)):↥I ↪ Fin I.card × Fin 1:=by
  classical
  let e:=Fintype.equivFin ↥I
  let f:↥I≃Fin I.card:=e.trans (Fin.castIso (by simp))
  exact ⟨fun j=>(f j,0),fun a b h=>f.injective (congrArg Prod.fst h)⟩

end XuGap.Filled.ActualConcreteOddSixteen432
```
Syntax guard: cellBits_injective uses finite decidability of ∀ a b:Fin16; if `by decide` cannot synthesize Function.Injective decidability, prove `∀a b : Fin16, cellBits a=cellBits b→a=b` by decide then exact it. Fin.castIso exact library spelling may be Fin.castLEquiv or Equiv.cast of type equality; use Fintype.equivFin with `Fin.cast (by simp)` and Fin.ext if needed. Do not use unverified native syntax as a score.

The raw hRaw inequality is exact ORIGINAL singleton Products(6) at weight7/2 and ε=(2·1−1)δ=δ; native oneSet needs cover exponent THREE. Original Limits3 Local sums explicitly instructs proof of Products(6) with extra one output cover, retaining input exponent2 and lift output, including startup bounded stencil/per-flag source. Thus actual hRaw follows from true earlier prepared singleton column and path-sup estimates at actual geometry, not silently using cover2. Each I in singleton choices is exactly one cell; code above uses actual cell bits, not counting repeated entries. This gives concrete Sources.individual conditional on that actual original singleton coefficient producer. Uniform C chosen for the one fixed label/profile family, not for arbitrary unbounded order.

For Sources.walk, each surviving cross entry reads at least one actual marked descendant in every I cell (even after profile differentiation, because complete original reads including deleted/projected origins retained). m=I.card≥2. Injection groupsOfSet with p=1. Pick first marked point per distinct cell along actual cover spanning tree traversal (all expanded path/repair/negative tests retained). Original proof Limits §3/Products §5 gives physical total traversal ≤C n b_l a_l, at least 2δ0(m−1) by distinct cell margin. To construct exact native Walk rather than assert cover inequality: space actual periodic torus, distance periodic metric, x(j) picked points in traversal order (outside used range arbitrary repeat last), τ(j) cumulative actual traversal edge length measured in enlarged-ball steps divided by fixed traversal conversion. Arrange τ0=0, τ_last≤n by enlarging W0=constant times physical cover diameter upper; each segment distance ≤W0 e^{−(19/20)d_l}(τ_next−τ_current), since b_l a_l≤C a0 e^{−(19/20)d_l}. Choose S.c≤2δ0/W0 and late onset so cover balls small enough; native apart literal. This is actual geometric traversal, not constructing a fictional line with chosen distances. Exact Walk.cover then gives original separation.

## 3. Concrete generated / Funded receipt from actual route source

Native generated(D_l,S,l,D_{l+1},r): for each finite selected s⊆crossSet at root z, decompose ∑ price r4 into one Funded(D',r,empty) degree1 cap T_l, and finitely many order j degree j+2 Funded(D',r,D'.localSet) cap P_l^(j+1). For our 16 labels, nonzero marked physical products have q≤16 (all nonempty external subsets disjoint), so j=0..14; no arbitrary-mark count issue on this concrete word. Fixed degree factorial harmless in actual P_l constant, chosen independently of N. Original Sources.rule requires all 0<r≤1; all radii factors exact r^{|I|}=∏ r^{|I_v|} for legal disjoint input label sets, so positive term receipt before any assumed bound. Do NOT use existing D'.bound estimates in constructing Funded.

For each finite selected output cross entry, expand original full literal W route using earlier actual chosen route generator: actual finite raw/old/CAR branch, actual selected graph/log copies, mandatory B, ratio/rare, actual paths. Derive local scalar integrated C_d from physical same-used Gaussian + actual reference/instruction fibers, then use one actual canonical output list & global sign. Exact sender contraction makes numerical path geometry part of its originating factor, full physical key lift injective, true send/accept u cancellation, so independent positive per-slot route decorations at reserved cover rates. Allocate scalar price to actual per-entry and stable seed/rare supervertex as prior notes, no uniform C_d or post-cancellation bound. Expanded cover estimate from original Components(2): output n̂≤C_J(1+n/L)+C_J d+C_J D/b, output exp4 vs input exp2 paid by true path rates and h after L. Separate spare root-anchor kernel e^{-σ(n+d+D/b)} and spare child-support e^{-σ' n̂}; first sum roots by actual periodic distance ≤poly(b) and second child count via |Xhat|≤C_b n̂, e^{-σ' n̂} n̂^k/k! ≤σ'^{-k}. Group curve path support by actual picked route, not old n alone. Exact root-price source in B1 sender-attached/ExpandedCoverRootHit. Stable mandatory and rare one-rep charge from actual B/rare supervertex note. Trees retain exact positive original first-copy factorial (ordered labels/N!, not another divisor), log and restore distinct outer exponentials. For this fixed q≤16, aggregate and prescribed partitions finite loss at most 15! is allowed in fixed P_l; arbitrary-many theorem separately uses original aggregate, not uniform per labeled partition.

Construct actual Funded witness, not only a numerical g+q bound: 
(a) Linear: actual one-input T_l includes scalar W and ordinary return of G, preserves I, so cross output must have CROSS input. For fixed designated output root z, original Columns per-child L^-3 lowest even estimate (our odd stronger if applicable) and actual anchor child count L^4 yield C_J L, one child multiplier. For each true child u and finite selected cross input occurrence i, actual nonnegative local return coefficient a_{ui} (after all unmarked route pieces and output selection restrictions) times price r2; a_{ui}≤C_J L^-3 with strict spare. A leaf price a_{ui} at degree0 allowance that constant, then Funded.hit with local set empty and true cross input set at u. Sum over child roots by Funded.split; total allowance ≤C_J L≤T_l strict. If actual anchor placement uses a shifted root or path hit, use the EXACT original linear rooted hook/Columns bound with its true normalized placement (not literal same per-child identity without average). No arbitrary extra p_l factor in sharp linear source.
(b) Nonlinear: fixed marked count k. For each actual rooted tree template of incident factor/path/owner labels, traverse from output root z. At next marked hit retain its actual input root x and complete coefficient-entry identity; split over true possible roots with deterministic normalized kernel weights from root/slot/path spare (sum≤assigned bound). Before seeing entry, this kernel bound is independent of its numerical value; after hit, its full enlarged support/slot/path data choose children and further roots, as constructor Funded.hit allows. Local/cross input sets may be different based on true original labels. At each chosen root use both finite sets in its Sheet. Factors without new marked occurrence are positive split branches (unmarked labels, actual source variant, graph/ratio/seed/etc). Child attachment tree factorial and spare provide a common cap on all its adaptive continuation branches; budget counts remaining k only, not number of external labels. At leaf k=0 actual remaining scalar path factor ≤allocated allowance. At arbitrary split use actual numerical budget weights (including deterministic tree/divisor and unmarked envelope) so sum of allocated allowances≤parent. Illegal repeated external labels terminate zero via shrink/empty split; independent positive overcount only after validity. This is an actual recursive template of Funded, not an inference from `rawStep` or global g,q bounds. At end sum finite tree templates with first/outer divisors, actual stable rooted aggregation gives allowance ≤P_l'^{k−1} with P_l'<P_l chosen by fixed q delay/room, using original polynomial scale estimate. For infinite regular/log/restore series use original Cold2 finite strict spare receipt: finite subsums converge monotonically to abs majorant; for X>0 pick t>1 with t P_l'^{k−1}≤P_l^{k−1}, finite M_F≥X/t, scale tree and inflate cap then shrink. X=0 empty split at any degree. Construct k=1 analog with T_l'<T_l. Actual finite output selection decomposes into these finitely many k categories, j=k−2; gives literal generated signature for each r. Essential remaining native supplier: actual complete chronological term bank and deterministic full path sup/region/owner rates specialized on that bank (previous sources), not this combinatoric Funded recursion itself. Fitting same R/z and physical integration remains source equality.

```lean
namespace XuGap.Filled.ActualConcreteOddSixteen432
variable {Λ:Type} (D:Sheet Λ) (r:ℝ) (E:D.root→Set D.index)

/-- Direct Funded constructor used for actual deterministic root-choice
weights after each hit context. a,b are the actual continuation
values for each FULL entry, including its support/path record. -/
theorem actualRootWeightedHit {k:ℕ}(R:Finset D.root)
    (S T:D.root→Finset D.index)(a b:D.root→D.index→ℝ)
    (c:D.root→ℝ)(C:ℝ)
    (hc:∀z∈R,0≤c z)(hcap:∑z∈R,c z≤C)
    (hs:∀z∈R,(↑(S z):Set D.index)⊆E z)
    (ht:∀z∈R,(↑(T z):Set D.index)⊆D.crossSet z)
    (ha:∀z∈R,∀i∈S z,Funded D r E k (c z) (a z i))
    (hb:∀z∈R,∀i∈T z,Funded D r E k (c z) (b z i)) :
    Funded D r E (k+1) C
      (∑z∈R,((∑i∈S z,price r 2 (D.x i)*a z i)+
                    ∑i∈T z,price r 2 (D.x i)*b z i)):=by
  exact Funded.split R c _ hcap (fun z hz=>
    Funded.hit (hc z hz) z z (S z) (T z) (hs z hz) (ht z hz)
      (a z) (b z) (ha z hz) (hb z hz))

/-- One true linear CROSS input, from actual rooted child/anchor bank.
Each numerical continuation bound already includes actual unmarked
pieces. No local input and no degree-two replacement. -/
theorem actualLinearCrossReceipt (R:Finset D.root)
    (T:D.root→Finset D.index)(b:D.root→D.index→ℝ)
    (c:D.root→ℝ)(C:ℝ)
    (hc:∀z∈R,0≤c z)(hcap:∑z∈R,c z≤C)
    (ht:∀z∈R,(↑(T z):Set D.index)⊆D.crossSet z)
    (hb:∀z∈R,∀i∈T z,b z i≤c z):
    Funded D r (fun _=>∅) 1 C
      (∑z∈R,∑i∈T z,price r 2 (D.x i)*b z i):=by
  have h:=actualRootWeightedHit D r (fun _=>∅) (k:=0) R (fun _=>∅) T
    (fun _ _=>0) b c C hc hcap
    (fun _ _=>by simp) ht (fun _ _ _ hi=>False.elim (Finset.notMem_empty _ hi))
    (fun z hz i hi=>Funded.leaf (hb z hz i hi))
  simpa using h

end XuGap.Filled.ActualConcreteOddSixteen432
```
These exact constructors consume the actual positive weights and adaptive continuations, not a global norm premise. Existing Cold2 finite Funded receipt lemma/scale proof applies. Native replay absent.

## 4. Concrete Account and OrderedActions handoff

Take final terminal exponent ID type Σl, actual literal stage entry index D_l.index, with kind retained or emitted in its actual index. Select genuine terminal finite truncation s: singleton retained at B.t, cross retained only at B.t, cross emitted scalar W_l at original generation l≥B.t (l<N); actual singleton W_l and all pending scalar subtractions zero by odd parity, no cross subtraction. rem=∅, scalars inequality trivial with B.M≥0. terminal=s restricted to l=B.t and local singleton, mix(l)=s restricted to cross at that l; all actual terminal selections covered. Each ticket j maps to actual stage root and same literal D_l index through sigma equality l, exact_entry definitional; (root,index) injection since stable ID no numeric dedup, and each stage index appears once. Root count ≤actual mesh V_l = cells*(ℓ/a0)^4 exp(4d_l). At N no cross, no issue hard fine-vs-MID root count; terminal t fixed after actual first step. Degree singleton exactly1≤S.p. This directly yields Account for actual record bank, not arbitrary certificate. U10 constructs OrderedActions on same terminal normalized reference probability using actual selected compatible unmarked ket ψ, original interleaving factors, canonical Fock H projection. Our concrete terminal H=P_M(Ustar) on actual repaired cap is true orthogonal projection; p_i=create((1−H)e_i), h_j=remove(H e_j), physical row norm≤1, real Hermitian frame/AP unitary. h≥1 unweights scaled output (h^-m≤1), so actual marked branch operator ≤its Entry.cost; plus bra norm1, common unmarked scalar compensation u_s and actual absolute background allowance exp(cells B.u). Each nonzero selected terminal subset contains all 16 distinct external names once (all even in combined parity), OrderedActions denominator actual interleavings preserved. U10 terminal field-order/contact identity needed for exact LocalExpansion. No native full producer/score.