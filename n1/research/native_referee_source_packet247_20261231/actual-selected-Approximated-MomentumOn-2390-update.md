# Actual selected Approximated W M and MomentumOn for #2390, before points

External #2390 head 23ccbfdf4fd249d425bb4729fad52bbd366287c2: exact Statements/MomentumFromLower.lean blob0e223cd8dd2868919e5fa27ae67f019f75d62d65, Approximated W M and MomentumOn W M. Exact null proof NullFromLower.lean blob49b289c77b3391b54dc6562942d69d59bccc2646, smeared part strong induction on number of non-M outside labels using A_Small.replaceSide; point part calls already closed PointsFromWords from PeriodicLaws + WordLaws.momentum. Thus use actual MomentumFromLower FIRST, then their NullFromLower; no duplicated proof and no point prerequisite. Existing actual independent heat prepoint proof remains separate. Exact old physical source same law hard-two target (not original single-grid model substitution): accepted actual increasing-order common selected W, finite high measured Generation (D01 note target-hard-two-actual-Generation-measured-finite-Finsupp-column-and-all-J-source-dec31.md), old lowest normalizer/frame (D01 target-hard-two-actual-lowest-stress-normalization-t-dual-and-native-prepoint-Ward-dec31.md), actual period positivity/many/translation. No new fitting or separate W.

## 1. Finite lower M and actual Generation operand
Let M be image in the true actual continuum separated-W quotient of old labels of engineering weight ≤9/2, including actual preserved derivative classes, finite scalar unit and all chosen irreducible rows. If using raw finite vector space L_low and common old→new normalization map r, M=range(r|L_low), finite-dimensional. Exact actual old/new ≤4.5 common comparison on same selected bare law (previous accepted source) proves that every label in M is represented by an actual old lower linear combination; parity involution preserves weight and M. No rank guess: upper finite dimension automatic, actual invertible physical free reading/true null source from earlier Generation establishes spanning high→lower.

Actual measured Generation Thm2(a) (not Cor2 which invokes cone) supplies for each fixed high v, f, bounded open region with compact closure strictly in negative half (old positive half under actual time reversal), finite prescribed actual broad spectator words, and ε>0 a single finite lower-word combination, all profiles in that region, with reflected Gram norm error ≤ε simultaneously. Actual finite source is cold2-prerotation-native/ActualHighFiniteGeneration432.lean: actualTunedBasisLowerRead, actualTaylorMacroLowerRead, actualCombinationToFiniteRoster. D01 concrete measured d/N/E_q, inverse normalized column and null directions enter those declarations, not arbitrary generic approximation. Same finite coefficients for all finite J, including derivative shell contexts, no spectator-dependent field fit. Induct each finite engineering weight downward to ≤4.5, distributing small tolerances according to finite coefficient ℓ¹, one finite approximation for all prescribed J. This is the physical quantitative antecedent to the leaf below. Full native measured chronological supplier remains named; actual math source already independently accepted.

## 2. Exact arbitrary U and finite outside pairs, one translation and parity projection
Fix actual v,f,U open containing tsupport f, finite L of pairs (p,s), each Beside U (p++s) (disjoined outside words, all outside profiles disjoint closure U), ε>0. Choose R large enough tsupport f and every compact support of every p,s in finite L lie in ball0 R. V0=U∩ball0(R+1) contains support f, open with compact closure ⊆closure U, each outside support still disjoint closure V0. Thus source Generation's bounded region requirement is no restriction. Choose a=−(R+3)e3, one common translation of V0 and all finite exterior words. Closure V0 moves into strictly negative half and all translated exterior words do too. Can choose a sufficiently large integer multiple of fixed a0 instead (even weaker than continuous translations). Actual W has exact translation of all disjoined words before Momentum: actualHalfDisjoinedMotionBinding432.actualMoveInvariant from actual PeriodicLaws.translation + same outer limit, no point/rotation or stress premise. Translation of supports is exactly x↦x+a for shift(a)f; Point.shift_mem gives x−a in old support, converse by move-inverse. Homeomorphic closure translation preserves disjointness, membership and compactness. Thus all transformed one-slot and replacement words legal broad HalfDisjoined, and approximant transported back by shift(−a), still Inside M U.

Parity step if original Generation gives only prepended norm rather than two-sided: decompose v into ± homogeneous parts via central parity o.rot(−1,−1), and every label in each finite outside p,s into its homogeneous parts. This produces finitely many homogeneous contexts. Each M label's parity projection remains M. For homogeneous v_ε choose one E by the actual Generation norm for the joint list of all prepended contexts w=p++s. Split E terms into homogeneous words; keep total parity ε (empty word even). This does NOT require a new fit. Actual parity is an isometry on same broad OS Gram by exact same period parity law, so projection onto total parity ε·parity(w) of read(vw)−read(Ew) cannot increase norm. For each homogeneous w projection gives precisely read(vw)−read(E_ε w), so the same E_ε works for every w despite differing parity(w). Move v past p to its position and E_ε as a whole past p: both get the same sign (−1)^{parity(v)parity(p)} by exact graded permutation on separated joins. Equality of corresponding vectors follows testing all reflected broad words and density (or norm-square), not from raw CAR on coincident profiles. No fusion of supports. Thus norm error same for p v s and p E_ε s. For mix parity, sum E_+ and E_-; expand each original outside pair finite terms and choose each homogeneous tolerance ε/[2 max(1,#expanded contexts)] before actual Generation; triangle restores ≤ε for each original pair. This gives one finite E independent of pair, supports unchanged. All exterior contexts given before E, no exchange of quantifiers. D01 actual measured note already packages this all-J two-sided norm binding; no need redo parity in final native bridge, but the actual source relies on it exactly as stated.

## 3. Native small scalarization leaf on the actual broad read
Use same finite broad H and vec(w)=actualHalfReadWord read w; 0 for invalid words only (never read in this proof). Actual Ω=read([]) norm1 and vac=innerSL ℂ Ω map with ‖vac‖≤1, exact vac(vec w)=W w for HalfDisjoined w via actualHalfDisjoinedVacuumRead. Given finite J (the list L transformed and indexed by Fin L.length, with expanded homogeneous contexts if necessary), actual measured Generation yields B:Finsupp Word V ℂ supported allowed Inside M U′ and same simultaneous norm approximation. The following raw native leaf is new small exact correlation registration, using existing actualCombinationToFiniteRoster. It has no point, cone or Ward hypothesis. Source-only.
```lean
import ActualHighFiniteGeneration432
import ActualHalfDisjoinedCenteredSlabShift432
import TargetReconstruction.Statements.MomentumFromLower
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex TargetReconstruction.Rotation.ActualOriginal
open scoped BigOperators InnerProductSpace
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actualGenerationNormToFiniteCorrelations
    {J : Type} [Fintype J]
    (W : Word V→ℂ) (M : Submodule ℂ V) (U : Set Space)
    (vec : Word V→H) (vac : H→L[ℂ] ℂ) (hvac : ‖vac‖≤1)
    (readVac : ∀ w,HalfDisjoined w→vac (vec w)=W w)
    (prefix suffix : J→Word V) (v : V) (f : Test)
    (hcenter : ∀ j,HalfDisjoined (prefix j++(v,f)::suffix j))
    (hinside : ∀ j w, Inside M U w→HalfDisjoined (prefix j++w++suffix j))
    (B : LocalWordCombination V)
    (hB : B∈Finsupp.supported ℂ ℂ {w | Inside M U w})
    (ε : ℝ) (hε : 0≤ε)
    (hnorm : ∀ j,‖vec (prefix j++(v,f)::suffix j)-
      actualLocalRead vec prefix suffix j B‖≤ε) :
    ∃ E : List (ℂ×Word V), (∀ t∈E,Inside M U t.2) ∧
      ∀ j,‖W (prefix j++(v,f)::suffix j)-
        (E.map fun t=>t.1*W (prefix j++t.2++suffix j)).sum‖≤ε := by
  obtain ⟨m,c,w,hw,hread⟩ := actualCombinationToFiniteRoster vec prefix suffix
    {w | Inside M U w} B hB
  let E : List (ℂ×Word V) := List.ofFn fun i=>(c i,w i)
  refine ⟨E,?_,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hw i
  · intro j
    have hE : (E.map fun t=>t.1*W (prefix j++t.2++suffix j)).sum=
        vac (actualLocalRead vec prefix suffix j B) := by
      rw [hread j,map_sum]
      simp only [map_smul,smul_eq_mul]
      simp [E,List.map_ofFn,List.sum_ofFn,readVac _ (hinside j _ (hw _))]
    rw [hE,←readVac _ (hcenter j),←map_sub]
    calc
      _ ≤ ‖vac‖*‖vec (prefix j++(v,f)::suffix j)-
        actualLocalRead vec prefix suffix j B‖ := vac.le_opNorm _
      _ ≤ 1*ε := mul_le_mul hvac (hnorm j) (norm_nonneg _) zero_le_one
      _ = _ := one_mul ε
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualGenerationNormToFiniteCorrelations
```
Syntax notes: in hE, simp with hw i may require explicit Finset.sum_congr and individual readVac. List.sum_ofFn exact API check; alternatively List.ofFn summation converted by Fintype.sum_fin_eq_list_sum. Actual vac bound root has prior broad Gram completion extraction, full completion source native pending. This leaf uses actual finite roster not arbitrary sequence of W bounds. To implement whole Approximated theorem after local actual measured precursor, choose J=Fin L.length for the translated actual list, apply above then E_unshift=E.map (fun t=>(t.1,Point.move (-a) t.2)). Exact Point.move append/add/zero and actualMoveInvariant give original scalar inequality term-by-term. Geometry: hinside from transformed Beside + Inside (external Lower.Passage.insertWord lemma may be reused), plus support in strict negative half; same hcenter for singleton. LabelsIn unaffected by Point.move; support inverse membership via Point.shift_mem. No derivative of E required.

## 4. Actual lowest MomentumOn W M (not high point Ward)
Original old HigherAction and Older fields Corollary3(14) supply local translation shell for the fixed finite lower physical multiplet, with actual common bare old/new normalizations. Old conserved J/barJ and nonzero actual a calibrated by old Action(23)–(31)/PhysicalCharges, D01 actual OldStressTDual source (finite matrices), completely before cone. Define true old Θ by t-dual contracted actual current variation divided by actual a and subtract actual improvement profile coordinates. C1,C3 flux zero on compact χ by ordinary commutation of two test derivatives and antisymmetric epsilon; each derivative support remains within shell, no contact. For all old lower labels and arbitrary fixed separated outside old lower words:
 Σμ ω((Θ_old μσ,∂_oldμ χ)::u (v,f) u') = −ω(u(v,∂_oldσ f)u').
This is literal previously peer-accepted physical old Ward, not inferred solely from bilinear shell. Same selected W by actual fixed-family old→new common coefficient map r on lower ≤4.5. For each actual label in M=image old finite space, choose preimage in that finite old space (linear, lower); exact same W read on all finite words and all compact profiles under coordinate map. The target Euclidean old-physical coordinate map is y_sp=x_sp, y3=−x4 with e=(1,1,1,−1); this is DISTINCT from donor GoT pointEquiv on lower momentum/space conventions in spectral proof. For χ,f pull back by physical map, ∂_oldμ gives factor eμ times target derivative. Target MomentumOn Θ^Mom_{μσ}=−eμeσ r(Θ_old_{μσ}), then old negative derivative law multiplied by −eσ gives exact positive target right side W(u(v,∂σ f)u'). All supports/near-one conditions carried by linear isometry; Θ not required in M for native MomentumOn (it is actual lower dim4 anyway). This is precisely #2390 MomentumOn definition, all lower labels, no high approximation invoked, no pointwise Ward or e=0 in its proof. Must keep actual pre-δ low Ward before vacuum energy proof; same selected e=0 later for physical algebra.

## 5. Short closed composition recommended
Once actual Approximated (sections 1–3) and actual MomentumOn (section4) supplied, existing closed MomentumFromLower from #2372/#2382 gives WordLaws momentum BEFORE any points. Existing closed PointsFromWords (head #2390 blob032434a038221bb8b622505bf2c4deead02d45db) then gives canonical smooth G=pointsOf W and global integral. Existing closed NullFromLower from #2390 may be used exactly thereafter, and smeared side induction itself available beforehand. No need rebuild external proof or circularly use point derivative/forward cone for these inputs. Remaining LowerInputs includes actual all-label supercurrent flux, angular spin/mean, derivative of fields at points and low algebra, already separate physical source notes; not automatically closed by Approximated. Our direct compact heat point construction retained independent physical derivation and Wightman sharp energy bounds, not prerequisite of this shorter native root. Source-only until actual measured coefficient bank/low Ward and these bridge lemmas replayed. No score.

## 6. Exact common earlier translation geometry and inverse support (prepoint)
This is a concrete port detail for the remaining extension of the scalar finite roster, not a new analytic assumption. Let (L) be the given list in literal Approximated. Form the finite list (F=(v,f):: L.flatMap (fun (p,s)=>p++s)) of all profile rows (not a physical combined word; those outside contexts need not be mutually separated). Each row has compact support by the separate hypotheses. A finite compact union supplies (R>1) with every support in the closed ball of radius (R). Put (U_0=U\cap B(0,R+1)) and (a=-(R+3)e_3). (U_0) is open and contains the full support of (f); its closure lies in the closed ball of radius (R+1) and in closure (U). Define (U'=\{x:x-a\in U_0\}), the inverse image under the continuous affine map (x\mapsto x-a). It is open; closure (U'\subseteq\{x:x-a\in\overline{U_0}\}), since the right set is closed and contains (U'). Hence closure (U'\) has all times \(\le-2\) and is compact (homeomorphic to closure (U_0)); every moved exterior profile has time \(\le-3\). For any original p,s pair, disjointness of moved word follows from actualMoveDisjoined; if a point belongs to both closure U' and a moved exterior support, Point.shift_mem gives a point x-a in closure U0 and the original support, contradiction. No full rotations, smooth points or Momentum. Inside M U' words backshift to Inside M U using the exact inverse support lemma below. All occurrences preserve labels and order. A moved singleton lies in Inside M U' only if v∈M, so establish legal center join using Lower.Passage.slot (NOT insertWord with an unwarranted v∈M). For E lower roster use insertWord. Each valid shifted join is HalfDisjoined by the common time bound on U' and on all shifted exterior rows. This proves hcenter and hinside of the scalar lemma without time order. Choose the same approximation E in U' and move all terms by -a, with actualMoveZero/Add and actualMoveInvariant (valid Disjoined words, not arbitrary list). List.map_map and actualMoveAppend give exact same numerical sum, including empty-word scalar. The target approximation uses original U, not closure U0 or some cut-off support of f.

A small native geometric source candidate, using actual prepoint move namespace and the exact external packet2390 PassA, with explicit type and no lower label crossing. Source-only. For forward shift of a support membership use the inverse lemma from actualMoveAdd/Zero rather than asserting exact support equality:
```lean
import ActualHalfDisjoinedMotionBinding432
import TargetReconstruction.MomentumFromLower.PassA
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper TargetReconstruction.Periodic
open scoped Topology SchwartzMap
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def actualMovedRoom (a : Space) (U : Set Space) : Set Space :=
  (fun x : Space => x-a) ⁻¹' U

theorem actualMovedRoomClosure (a : Space) (U : Set Space) :
    closure (actualMovedRoom a U) ⊆ actualMovedRoom a (closure U) := by
  apply closure_minimal
  · exact Set.preimage_mono subset_closure
  · exact isClosed_closure.preimage (continuous_id.sub continuous_const)

theorem actualMoveBeside (a : Space) {U : Set Space} {w : Word V}
    (h : Beside U w) : Beside (actualMovedRoom a U) (Point.move a w) := by
  refine ⟨actualMoveDisjoined a h.1,?_⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (h.2 f hf) (actualMovedRoomClosure a U hx) (Point.shift_mem hy)

theorem actualMoveInside (a : Space) (M : Submodule ℂ V) {U : Set Space} {w : Word V}
    (h : Inside M U w) : Inside M (actualMovedRoom a U) (Point.move a w) := by
  refine ⟨actualMoveDisjoined a h.1,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h.2.1 f hf
  · intro e he x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact h.2.2 f hf (Point.shift_mem hx)

theorem actualUnmoveInside (a : Space) (M : Submodule ℂ V) {U : Set Space} {w : Word V}
    (h : Inside M (actualMovedRoom a U) w) : Inside M U (Point.move (-a) w) := by
  have hm := actualMoveInside (-a) M h
  have hroom : actualMovedRoom (-a) (actualMovedRoom a U)=U := by
    ext x
    simp [actualMovedRoom,sub_neg_eq_add]
  rwa [hroom] at hm
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
```
This preserves exact compactness via actualMoveDisjoined, membership via map, and closure via ordinary continuous preimage. The real analytic source still the measured finite higher-Generation bank; these geometric moves cannot manufacture it. Native full #2390 import replay not performed.

## 7. Simplification: scalar parity projection alone suffices (before full Hilbert parity isometry)
The exact #2390 asks only scalar estimates, so after applying the genuine measured norm Generation for homogeneous center v and all homogeneous outside words p++s at the LEFT, use the unit vacuum read first. The finite E may contain nonhomogeneous labels; split every label by actualParityPart (o) b (the already drafted ActualPrePointStrictKernel432), giving finite expansion of each W by actualSelectedLabelMultilinear and actualParityPartSum (ActualPrePointSelectedGradedSwap432, both prepoint statements even though donor import chain currently also mentions strict slab). Because M stable under o.par, each part remains in M; each word keeps tests, support and slot order. Define E_b by retaining exactly the tuples of total parity b of center v. For each homogeneous outside context q, if its total parity equals b then all E terms of opposite parity have zero W when joined with q. This is actual same-law global parity invariance of disjoined W from periodic identity central (-1,-1) (the actual finite signed representation, no arbitrary angle); graded word linearity gives W=−W for odd total parity. Thus replacing E by E_b leaves that context's scalar sum exactly unchanged. If q parity differs from b, both original scalar W((v,f)::q) and every retained E_b joined scalar vanish, so error is exactly zero. Therefore E_b satisfies ALL scalar left-end estimates with same bound. Move E_b across p (each homogeneous occurrence crossing the entire prefix) with the same sign (−1)^{b·pParity} as center; no Gram parity projection native prerequisite. For arbitrary v and outside labels, split v into two actual parts, each outside word into all finite occurrence parity tuples using multilinearity, solve once per v-part simultaneously for the entire expanded outside list, and add E_0 and E_1. The number of terms per context is at most 2^(length p+length s); choose input tolerance ε/(2·max(1,max_{q∈L}2^length q)). Then exact triangle inequality gives ε. No derivative or coefficient control needed by #2390. This allows native registration to use actual prepoint local parity and swaps only, avoiding a separate Hilbert parity-isometry proof. The exact central parity invariance must come from the actual PeriodicLaws/WordLaws, not arbitrary rotation beyond the finite signed representation.

Scalarization proof syntax note: root-pinned Mathlib actual List.sum_ofFn present (Mathlib/InformationTheory/Coding/KraftMcMillan.lean uses it); after `rw [hread j,map_sum]`, `simp only [map_smul,smul_eq_mul]`, use `simp only [E,List.map_ofFn,List.sum_ofFn]`, then `apply Finset.sum_congr rfl; intro i hi; rw [readVac _ (hinside j _ (hw i))]`. This avoids simp choosing an arbitrary indexed inside witness. Instantiate vec as actualHalfReadWord read already defined in ActualHalfDisjoinedCenteredSlabShift432; hVac from actualHalfDisjoinedVacuumRead with `actualHalfReadWord_eq read ⟨w,hw⟩`, not a synthetic Hilbert map. Existing actual finite broad completion still source-only as discussed.

Independent D01 NARROW ACCEPT §§1–4 at 07:15: simultaneous common translation and exact homogeneous norm projection/move, target signed old Ward, measured all-J and common old/new assumptions retained. No native replay. Section 7 is further simplification, not reviewed yet.

Parity input clarification: if the native finite right-angle lemma for central (-1,-1) is not yet available, use literal selected lattice parity: the finite normalized Grassmann law is invariant under λ→−λ (quadratic action, even total number of real Grassmann coordinates, gauge density independent of λ); each odd physical centered source word changes sign, each even source unchanged. Actual Z parity block and high representative section semilinear central parity equivariance already source-pinned. Hence odd homogeneous word expectation is exactly zero at finite cutoff and in fixed-period plus outer same-law W. No full Point RightAngles, spectral cone or arbitrary spin transformation needed. This is stronger than relying on an eventual finite right-angle lemma. If using PeriodicLaws.rotation instead, it only supplies the finite right-angle clause with central pair, not the later full point RightAngles record.

## 8. Exact signed low momentum read on target same W (native source port)
After old label map r and physical time flip have been implemented, the transported source in §4 is precisely the following old-sign read, already in target tests and labels: Σμ eμ W((rΘold_{μσ},derμχ)::word)=−eσ W(word_{derσ f}). No full angle or point operation. The remaining native finite sign normalization is literal. It can use compact geometry already proved in packet2390 Lower.Passage.slot and zoneDer. Define e(μ)=if μ=3 then −1 else 1, as ℂ. All old test profile pullbacks are LINEAR (not anti-linear mirrorT); no conjugation in this coordinate transport. Source port:
```lean
import TargetReconstruction.MomentumFromLower.PassA
import Mathlib.Tactic.LinearCombination
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Words TargetReconstruction.Lower.Passage
open scoped Topology BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def actualOldTimeSign (μ : Fin 4) : ℂ := if μ=3 then -1 else 1

theorem actualOldTimeSign_sq (μ : Fin 4) : actualOldTimeSign μ*actualOldTimeSign μ=1 := by
  unfold actualOldTimeSign
  split <;> norm_num

theorem actualSelectedMomentumOnOldStress
    (W : Word V→ℂ) (M : Submodule ℂ V) (law : SmearedLaws W)
    (ToldInTarget : Fin 4→Fin 4→V)
    (old : ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4),
      LabelsIn M (u++(v,f)::u') → Disjoined (u++(v,f)::u') → HasCompactSupport χ →
      (∀ x∈tsupport f,∀ᶠ x' in 𝓝 x,χ x'=1) →
      (∀ e∈u++u',Disjoint (tsupport χ) (tsupport e.2)) →
      ∑ μ,actualOldTimeSign μ*W ((ToldInTarget μ σ,der μ χ)::(u++(v,f)::u'))=
        -actualOldTimeSign σ*W (u++(v,der σ f)::u')) : MomentumOn W M := by
  refine ⟨fun μ σ=>(-actualOldTimeSign μ*actualOldTimeSign σ) • ToldInTarget μ σ,?_⟩
  intro u u' v f χ σ hM hw hχ hone hsep
  let w := u++(v,f)::u'
  have zonef : tsupport f ⊆ zone χ := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr (hone x hx)
  have hjoin (μ : Fin 4) : Disjoined ((ToldInTarget μ σ,der μ χ)::w) := by
    apply (slot (p:=[]) (s:=w)).mpr
    refine ⟨hw,IsCompact.of_isClosed_subset hχ (isClosed_tsupport _) (derSub μ χ),?_⟩
    intro e he
    dsimp [w] at he
    rcases List.mem_append.mp he with hu|ht
    · exact (hsep e (List.mem_append_left _ hu)).mono_left (derSub μ χ)
    · rcases List.mem_cons.mp ht with rfl|hu'
      · exact (zoneDer χ μ).symm.mono_right zonef
      · exact (hsep e (List.mem_append_right _ hu')).mono_left (derSub μ χ)
  have lin (μ : Fin 4) (z : ℂ) :
      W (((z • ToldInTarget μ σ),der μ χ)::w)=z*W ((ToldInTarget μ σ,der μ χ)::w) := by
    have h0 := law.linear_label [] w 1 (ToldInTarget μ σ) 0 (der μ χ) (hjoin μ)
    simp only [one_smul,add_zero,one_mul,List.nil_append] at h0
    have hz : W ((0,der μ χ)::w)=0 := by linear_combination -h0
    have hh := law.linear_label [] w z (ToldInTarget μ σ) 0 (der μ χ) (hjoin μ)
    simpa only [List.nil_append,add_zero,hz] using hh
  change (∑ μ,W (((-actualOldTimeSign μ*actualOldTimeSign σ) • ToldInTarget μ σ,der μ χ)::w))=
    W (u++(v,der σ f)::u')
  simp only [lin]
  calc
    _ = -actualOldTimeSign σ * (∑ μ,actualOldTimeSign μ*W ((ToldInTarget μ σ,der μ χ)::w)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [old u u' v f χ σ hM hw hχ hone hsep]
      rw [←mul_assoc,neg_mul_neg,actualOldTimeSign_sq,one_mul]
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
```
Syntax-only caveats: slot with p=[] needs simpa only [List.nil_append] (definitionally same proposition). The finite complex linear cancellation could instead use h0 add_right_cancel. Most crucial old in theorem is the actual original ≤9/2 common-law source already transported by exact physical coordinate and preimage map, not an arbitrary postulated all-label Ward or target MomentumOn. This code handles only the explicit final signed finite combination and legal compact shell. Actual typed old source remains unpaid until original numerical normalization/low Ward and common map natively registered. No score.

## 9. Next literal #2390 LowerInputs clause: all-label derivative without cone or direct point rows
Exact Statements/LowerInputs carries `LowerLaws.derivative` unchanged (HasDerivAt of pointsOf W for every v,k,i,x), while its other four null identities are only beside M; `LowerVariation.spin,mean` and `UpperFluxLaws.flux` still all labels. The existing old actual high derivative source is not a point assumption: literal ScheduleSymmetry §1 defines V e_ν by Ō(V e_ν;g)=Ō(V;∂_ν g), tests identical for all nested weights, and Columns (7) maps commute with e_ν. Thus actual target label derivative d_μ=−eμ r e^old_μ r^{-1} in the physical coordinate map y3=−x4 (minus for all spatial axes, plus for temporal), with r understood as actual target common high quotient transport, not an inverse on redundant raw labels. Equivalently define directly on the actual target jet quotient by Ō(d_μ v;f)=−Ō(v;der μ f). On every legal disjoint word this is the literal differentiated profile insertion, no all-label SUSY Ward or spectral property. Null subspace invariant because derivatives of support remain inside support and nulls tested beside all words. This exact sign cannot be replaced by +eμ: old e_μ is a profile derivative, not the point derivative of the field.

After actual #2390 MomentumOn + Approximated + PeriodicLaws closes WordLaws and pointsFromWords, fix any injective y and product compact balls with disjoint closures. For labels v and its d_μ v at a chosen slot i, set H(x)=∂_{x_i,μ} pointsOf W(x;v labels)−pointsOf W(x;d_μ v labels). Both terms continuous on this open product. For arbitrary compact smooth tensor test supported in smaller balls, the actual source differentiated profile identity and pointsFromWords integral give ∫(∏g_j)H=0: integrate by parts in x_i,μ inside the product chart, no boundary because every tensor profile compactly supported in its own ball. Choose all g_j nonnegative probability bumps in arbitrarily small balls around y_j. Continuity and positivity make each integral converge to H(y); hence H(y)=0. Smoothness implies HasDerivAt along x_i+t eμ and value exactly the d_μ v insertion. This pays the all-label derivative *after* Momentum, without using old cone or direct heat point kernel. The support of the derivative g_i remains inside its own compact support and all legal W identities remain separated. The native source still must implement the literal profile-derivative map on the actual high quotient and this IBP; no point-law premise or new selectand.

Precise old pin for profile operator sign: overlap_schedule_symmetry_dec26.md §1, rendered local /tmp/cold2-symmetry.md lines 61–72 defines V e_ν as profile derivative and notes same tests/nested Q, Columns commute. Existing HigherAction (15) and actual old finite Ward source remain separate for AlgebraOn; original low current conservation and tensor antisymmetry are tested only beside M by NullOn, including empty exterior, and need the already accepted old/common field map. High angular/odd local actions from actual thin-shell source remain the independent all-label operands, now can use canonical points AFTER this order; no native theorem/score claimed.

Clarification on §9: actual old-to-increasing common-family map r is only proved at ≤4.5. The displayed conjugation is mnemonic for the sign where an old label exists; DO NOT assume r extends to arbitrary high labels. On all high labels define d directly by the actual increasing-family target profile jet action with minus sign. Its actual tangent coordinate is y and the profile derivative identity is sufficient; old e-sign comparison only on common lower subspace. Thus no missing old high map is inserted.

## 10. Native finite scalar parity-selection leaf (no additional physical premise)
If the split roster is represented as tagged scalar correlations `L : List (Bool × ℂ)` where tag is the total parity of its lower word and scalar is its original coefficient times same selected W with fixed homogeneous outside word, then all terms tagged differently from context parity vanish by the actual finite Berezin parity law. The exact finite projection can be compiled as an isolated small leaf and then specialized to each actual homogeneous context; it is not a replacement for measured Generation. Source-only:
```lean
import Mathlib.Data.Complex.Basic
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint

theorem actualParitySelectedScalar (L : List (Bool×ℂ)) (b q : Bool)
    (hzero : ∀ t∈L,t.1≠q→t.2=0) :
    ((L.filter fun t=>t.1==b).map Prod.snd).sum =
      if b=q then (L.map Prod.snd).sum else 0 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht : t.1≠q→t.2=0 := hzero t List.mem_cons_self
    have hh : ∀ s∈L,s.1≠q→s.2=0 := fun s hs=>hzero s (List.mem_cons_of_mem _ hs)
    specialize ih hh
    rcases t with ⟨t,c⟩
    cases b <;> cases q <;> cases t <;> simp_all
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualParitySelectedScalar
```
For exact list of split E terms define L by map t ↦ (totalParity t.word, coefficient t * W(t.word++q.word)); hzero from actual same-law odd homogeneous moment vanishing. No dependence on outside q in the *selected roster* itself: filter by center b only, then this scalar lemma applied to each q independently. This is why the original all-J common coefficient requirement survives parity projection, whereas independent q approximants would not satisfy #2390. Native uncompiled.
