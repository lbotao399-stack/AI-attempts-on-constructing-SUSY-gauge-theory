# Scope review of the current surfaces and the Hamiltonian graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · F01–F10 and U11 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author.
OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer. No external review.

**Scope ACCEPT** for the conditional construction [chargeOfSurface](FieldMatch/SurfaceBridge.lean) 76–78, its closed operator laws and [gap_of_current_surfaces](FieldMatch/SurfaceGap.lean) 25–143. The proof constructs charges on a supplied positive cyclic sector from elementary local actions and two sets of vacuum matrix elements. The last implication also takes a continuum superalgebra and requires agreement of elementary variations. The physical source matching remains open.

| Item | Git object |
|---|---|
| Input | 82d5867acb379fdfedac52a82e96818843433378 |
| Proof | 55be09410a528868a01cd4ec190e23062173e4be |
| Root tree | 7e6c328c37f16721abf7f24e4946bdd5d6007767 |
| Input FieldMatch tree | d772b2cbd491911fd5a59ba01dded22ec29ea2eb |
| Reviewed FieldMatch tree | 70bb0bca48296fe570d72c3d9ef0d79145db0213 |
| Unchanged official Xu package tree | cb9736185f27eefcd9fc8dec48b1d7fdd3327de0 |
| [Manifest](FieldMatch/Sources.sha256) | f834fa62779409104058ad893c62494a32137bdb |
| [Reviewed note](overlap_charge_surfaces_dec29.md) | ff04369bd3569aff2003a3d571f13ba9d7e3f5fd |
| [Lower Pauli frame](../mass_gap_u11_actual_word_graph_lower_pauli_20261229/README.md) | 741ffbf3d932525ed7739c9f0b86a0fdefae792a |
| [Algebra](overlap_supercharge_algebra_dec25.md) | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Flux](overlap_sector_flux_dec26.md) | 079eced5d5d0d67d1eac5d952c66d3c8f75ae13b |
| [Profiles](overlap_norm_charges_dec26.md) | 1e98715c10fbfb5ad50f63ccba0405e9e37b9994 |
| [Domains](overlap_closed_adjoint_domains_dec26.md) | cbd6364eb3c9711ddb11467f45c0b2a3a212411e |
| [Frames](overlap_sector_frames_dec26.md) | 5700b47d1f3d8f76f2afa18e2262a5648991b949 |
| [Common sectors](overlap_common_fields_dec29.md) | 7026cba3501b4fbd0faed2a94964ac7089d8ca5d |
| [Continuum](../mass_gap_formal_20261227/LocalBounds/Continuum.lean) | 6f6f33ad07eb2aea5de3bc9b29779ecd0d82ccea |
| [Small](../mass_gap_formal_20261227/LocalBounds/Small.lean) | 09c3ae6dd3667994183eae1c11eb3d4d0e836273 |

## 1. Frame and local inputs

For the primary momentum bispinor $M=H+\boldsymbol\sigma\cdot\mathbf P_{\rm primary}$ and $\varepsilon=\mathrm i\sigma_2$, the exchange of the primary charges with their adjoints transposes the mixed bracket. With the primary coefficient $a>0$,

$$
\frac{2}{a}\,\varepsilon (aM)^{\mathsf T}\varepsilon^{\mathsf T}
=2\begin{pmatrix}
H-P_3&-P_1+\mathrm iP_2\\
-P_1-\mathrm iP_2&H+P_3
\end{pmatrix}.
$$

Here $P_j$ are the primary spatial components. Replacing them by the negatives of the lower components gives exactly twice [momentumOp](FieldMatch/FluxCharges.lean) 31–40. At $H=P_3=1$, $P_1=P_2=0$, the correct diagonal is $(0,4)$, while using the unchanged primary matrix gives $(4,0)$. The new modules start with the lower generators. The primary comparison and the coefficient $a$ require separate physical identification.

Write $D$ for the supplied smooth domain, $\Gamma$ for the grading and $\Omega$ for the unit vacuum. In [LocalCurrent](FieldMatch/SurfaceCurrent.lean) 31–39 each integer index gives an odd element $T$ of the algebra of compactly smeared field polynomials on $D$. The hypotheses are exact eventual constancy of $[T,X\}=TX-\Gamma X\Gamma T$ on each elementary generator $X$ and convergence

$$
\langle T\Omega,X\Omega\rangle\longrightarrow0,\qquad
\langle T^\dagger\Omega,X\Omega\rangle\longrightarrow0
$$

for every fixed polynomial $X$. The dagger is the core adjoint at the same radius. These vacuum tests on the polynomial vectors give no uniform norm bound or weak convergence on the whole Hilbert space. Flux (2) gives the relevant decay under its hypotheses for fixed real profiles. Profiles §§5–6 concern radius-dependent complex profiles whose literal adjoints require separate care. `LocalCurrent` specifies neither a spacetime support radius nor a formula in terms of a particular Noether current.

[CurrentSurfaces](FieldMatch/SurfaceFrame.lean) 32–37 assumes, for each elementary generator, eventual zero ordinary commutators with each same-chirality anticommutator, and with each mixed anticommutator minus twice the corresponding lower momentum entry. This applies to all pairs of component labels. It also assumes eventual zero graded commutators with $[P_\mu,T_i]$ for all four lower generators. Each double expression uses one common integer for its two factors. The integer threshold may depend on the generator. Central terms invisible to these tests are left undetermined at finite radius.

## 2. What the local actions imply

[SurfaceGrading](FieldMatch/SurfaceGrading.lean) 31–89 and [SurfacePlateau](FieldMatch/SurfacePlateau.lean) 18–74 prove the twisted Leibniz and Jacobi identities. For odd $T,U$,

$$
[T,XY\}=[T,X\}Y+\Gamma X\Gamma[T,Y\},\qquad
[T,[U,X\}\}+[U,[T,X\}\}=[TU+UT,X].
$$

[SurfacePolynomial](FieldMatch/SurfacePolynomial.lean) 29–76 preserves the polynomial algebra under grading and dagger. Thus $[T^\dagger,X\}=-[T,\Gamma X^\dagger\Gamma\}^\dagger$ transfers stabilization to the reflected row. Induction extends stabilization and zero action from letters to polynomials. [SurfaceValues](FieldMatch/SurfaceValues.lean) 33–77 gives a linear reading by applying the stabilized polynomial to $\Omega$. Its weak identification uses

$$
\langle TX\Omega,Y\Omega\rangle-\langle[T,X\}\Omega,Y\Omega\rangle
=\langle T\Omega,\Gamma X^\dagger\Gamma Y\Omega\rangle\longrightarrow0 .
$$

The right test is fixed. [SurfaceWard](FieldMatch/SurfaceWard.lean) 48–76 takes both limits in the core pairing and uses the even vacuum for oddness. [SurfaceDouble](FieldMatch/SurfaceDouble.lean) 36–80 first fixes the two inner stabilized polynomials. A finite intersection then supplies the same integer for both inner actions, both outer actions on the fixed polynomials and the double commutator. No limit of a product of two varying vacuum vectors occurs.

[SurfaceDerivatives](FieldMatch/SurfaceDerivatives.lean) 18–81 and [SurfaceFrame](FieldMatch/SurfaceFrame.lean) 50–97 invert the four mixed entries by `D1.cart_spin`. Each $[P_\mu,X]$ belongs to the polynomial algebra. The shell hypothesis then gives translation compatibility. The momentum acts by zero on the vacuum by the zero-energy band estimate. [SurfaceBridge](FieldMatch/SurfaceBridge.lean) 43–78 supplies the adjoint, parity, translation, same-chirality and mixed identities of `FluxReadings`.

## 3. Completion and maximal domains

For a polynomial vector $x$, [FluxGram](FieldMatch/FluxGram.lean) 43–68 gives diagonal entries $2\operatorname{Re}\langle x,(H\pm P_3)x\rangle$ in the lower frame. For any one reading $A$ among $Q_i,\bar Q_i$, with $i=0,1$,

$$
\|Ax\|^2\le
\sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
(\|Q_i x\|^2+\|\bar Q_i x\|^2)
=4\operatorname{Re}\langle x,Hx\rangle
\le(\|x\|+\|Hx\|)^2 .
$$

Thus word relations map to zero. [FluxFields](FieldMatch/FluxFields.lean) 40–68 uses the supplied positivity, Hilbert cyclicity and the translation result `Fields.energy_cyclic` of Continuum 4825–4867. Both $\|x\|$ and $\|Hx\|$ are bounded by $\|(1+H)x\|$. The graph approximation follows for the words and hence for the polynomials. [FluxWordCore](FieldMatch/FluxWordCore.lean) 24–73 and [FluxCompletion](FieldMatch/FluxCompletion.lean) 24–76 apply the displayed bound to differences. Completeness gives limits, and testing against the total word range fixes them uniquely.

[FluxHamiltonian](FieldMatch/FluxHamiltonian.lean) 21–80 identifies the smooth Hamiltonian closure with the given self-adjoint `s.G`. [FluxSmooth](FieldMatch/FluxSmooth.lean) 34–78 transfers both adjointness and the weak time identity to $D$. For the extended reading $A$ this gives $\langle AHx,u\rangle=\langle Ax,Hu\rangle$ for every $u\in D$. Consequently $(Ax,AHx)$ belongs to the Hamiltonian graph. Iteration in the power domains puts $Ax$ in $D$. [FluxAlgebra](FieldMatch/FluxAlgebra.lean) 27–83 uses the formal adjoints and total word range twice to infer equality on $D$ from matrix elements. [FluxCharges](FieldMatch/FluxCharges.lean) 42–89 constructs and uniquely identifies the charges with these readings. The construction uses no previously supplied global superalgebra.

Let $P_n$ now denote the energy cut through the integer $n$ and $\overline A$ the Hilbert closure of an adjointable smooth operator reducing the cuts. [ChargeCutGraph](FieldMatch/ChargeCutGraph.lean) 40–69 restricts any adjoint graph pair $(x,y)$ to $A^\dagger P_nx=P_ny$. Strong exhaustion in both coordinates yields $(\overline A)^*=\overline{A^\dagger}$. [ChargeCutDomain](FieldMatch/ChargeCutDomain.lean) 21–66 and [ChargeMaximal](FieldMatch/ChargeMaximal.lean) 21–57 give

$$
(x,y)\in\operatorname{graph}\overline A
\iff \forall n,\ AP_nx=P_ny,\qquad
x\in D(\overline A)\iff \sup_n\|AP_nx\|<\infty .
$$

For the reverse domain implication, the bound controls $u\mapsto\langle x,A^\dagger u\rangle$ by passing to the limit from the cuts. [ChargeProduct](FieldMatch/ChargeProduct.lean) 21–68 proves inclusion of a composition in the closure of its smooth product. For $A^\dagger A$ the converse follows from $\|AP_nx\|^2=\operatorname{Re}\langle P_nx,P_ny\rangle\le\|x\|\|y\|$. There is no general converse for an arbitrary ordered pair in this proof.

For complex coefficients $z,w$, let $T$ be the closure of $zQ_0+wQ_1$ defined first on $D$. [ChargePolarization](FieldMatch/ChargePolarization.lean) 23–77 and [ChargeClosedSpin](FieldMatch/ChargeClosedSpin.lean) 23–75 give $T^2x=0$ on $D(T)$. The two summands $TP_nx,T^*P_nx$ are orthogonal. Splitting the cut norms gives the exact graph of the real closure as $T+T^*$ on $D(T)\cap D(T^*)$. This permits arbitrary polarizations, including zero. No individual chiral domain is identified with the common domain by this argument.

[PhysicalChargeGraph](FieldMatch/PhysicalChargeGraph.lean) 21–68 proves self-adjointness and the square graph by the four coefficients $z\bar z,z\bar w,w\bar z,w\bar w$ in Small 767–784. [FluxGraphs](FieldMatch/FluxGraphs.lean) 27–71 and [FluxRealGraphs](FieldMatch/FluxRealGraphs.lean) 27–65 identify the closures of the measured polynomial graphs, including the reflected and real ones. The two coordinate real squares add to $4H$ on each cut. [ChargeVacuum](FieldMatch/ChargeVacuum.lean) 21–66 therefore puts each cut of a joint zero into the smooth kernel of $H$. The supplied `Sector.unique` in Continuum 66–78 places it on $\mathbb C\Omega$. This proves the joint kernel assertion conditional on the sector vacuum hypotheses.

## 4. Second domain and gap endpoint

Write $Q_i,Q_i^*$ for the closed chiral components and their Hilbert adjoints. [ChargeFormDomain](FieldMatch/ChargeFormDomain.lean) 21–62 identifies the common first domain by boundedness of $\operatorname{Re}\langle P_nx,HP_nx\rangle$ over the cuts. The Lean predicate is `finiteEnergyForm`. [ChargeSecondEnergy](FieldMatch/ChargeSecondEnergy.lean) 22–67 commutes $H$ through each charge on $D$ and applies the smooth trace,

$$
\sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
\operatorname{Re}\big(\langle Q_ix,HQ_ix\rangle+
\langle Q_i^*x,HQ_i^*x\rangle\big)
=4\operatorname{Re}\langle x,H^2x\rangle
=4\|Hx\|^2 .
$$

Each term is nonnegative. At $P_nx$ this bounds each image in the common first form domain whenever $x\in D(H)$. Conversely, adding their four bounds controls $\|HP_nx\|^2$. [ChargeSecondDomain](FieldMatch/ChargeSecondDomain.lean) 42–80 identifies $D(H)$ with the common domain of all sixteen ordered compositions.

[ChargeHamiltonian](FieldMatch/ChargeHamiltonian.lean) 21–73 proves that the four diagonal compositions already suffice. If $u_i=Q_iQ_i^*x$ and $v_i=Q_i^*Q_ix$ exist, then

$$
4HP_nx=P_n
\sum_{\substack{i\in\{0,1\}\\\mathrm{spin\ components}}}
(u_i+v_i).
$$

The cut graph criterion identifies $Hx$ with one quarter of this sum. The reverse inclusion follows from all sixteen compositions. [ChargeBrackets](FieldMatch/ChargeBrackets.lean) 22–70 uses the two actual ordered product domains for each anticommutator. In the mixed case it proves membership in the closed graph of twice the corresponding lower momentum entry. The converse inclusion for a single mixed pair is outside that statement.

[SurfaceRepresentation](FieldMatch/SurfaceRepresentation.lean) 36–82 recovers both variations on every polynomial as identities on $D$. [SurfaceIdentity](FieldMatch/SurfaceIdentity.lean) 37–88 requires agreement against every polynomial pair for each elementary generator. The adjoint test extends agreement to operators. Algebra induction and the common vacuum then identify the undotted charges. [FluxIdentify](FieldMatch/FluxIdentify.lean) 28–48 recovers their partners by adjunction and all four translations by the mixed products.

[SurfaceClosed](FieldMatch/SurfaceClosed.lean) 35–74 packages the three reading graphs, real self-adjointness and domain, vacuum, joint kernel, diagonal trace graph, second-domain criterion, mixed inclusion and stabilized undotted variation. The directional square, nilpotence, same-chirality identities and reflected variation are separate proved lemmas. I compared [SurfaceGap](FieldMatch/SurfaceGap.lean) to [CommonAlmost](FieldMatch/CommonAlmost.lean). The initial binders through the point family agree. Around the charge argument positivity becomes explicit and cyclicity moves earlier. The new surface, ground and agreement inputs define `q` and its identification. After accounting for this change, the remaining spin, stress, current, chart, matching and angular requirements agree. Removing the extra `ClosedSurfaceLaws` conjunct leaves the conclusion byte for byte unchanged.

The shared list precedes the ambient data. For fixed admissible data a single conull condition precedes the choice of sector realization. Each matching realization has its own positive threshold, rank-one vacuum cut and nonzero joint-support mass bound. This permits a zero measure or no matching realization. The assigned massless SU(2) adjoint half-overlap route retains periodic links, four antiperiodic spin axes and signed normalization. It still needs physical current smears in the lower frame satisfying the elementary laws on the selected space, including the actual dagger tests, and the matching spin, stress, current, angular, ambient, periodic and magnetic data. No assertion of strong convergence of the finite-radius currents or of their equal-radius products enters. The [construction criteria](../../milestones/catalog.md) and [formal completion criteria](../mass_gap_formal_20261227/COMPLETION.md) are unchanged. No grade or score change.

## 5. Reproducible checks

I read the live issue and the pinned sources with `git show`. I ran `git diff --check` on the input and proof, then compared `git archive`, `git ls-tree`, `shasum -a 256` and isolated `python3 -I -B -W error` results. The 42-file diff comprises 38 new Lean files, the note, manifest, driver and generated research index. The 368 earlier Lean files are unchanged. The driver changes only the source digest, endpoint and goal. I regenerated the sorted source manifest, parsed imports and printed theorem names, checked their uniqueness and compared the graph with both `surfacedry1/inputs.json` and `surfacereplay1/inputs.json`. Every module is reachable from `SurfaceGap`. The graph grew from 453 to 500 internal import edges and from 1,174 to 1,339 reports.

| Added modules | Files | Recorded reports |
|---|---:|---:|
| Charge including PhysicalChargeGraph | 13 | 56 |
| Flux | 11 | 46 |
| Surface | 14 | 63 |
| Total | 38 | 165 |

The 3,260 added Lean lines match the individual scratch inputs. Each theorem has a corresponding printed report. In the recorded direct logs `surface_anti` lists only `propext`. The other 164 list `propext`, `Classical.choice` and `Quot.sound`. I matched 1,265 frozen parent sources to Git blobs, regenerated two aggregate sources and checked the recorded parent audit of 1,267 modules and 6,219 reports. All 918 shared Xu pins agree. The other 429 official modules are outside the graph. **The author's joint extension replay was running at review time.** This review covers the plan and individual records. I did not run a separate Lean replay.

I used exact pairs of integers for complex arithmetic. For all primary momentum components in $\{-3,\ldots,3\}$ the lower-frame identity passed 2,401 cases. Dropping the transpose failed 2,058. With $\Gamma=\operatorname{diag}(1,-1)$, two off-diagonal matrices $T,U$ and an arbitrary two-by-two matrix $X$, all free entries in $\{0,1,\mathrm i\}$, the dagger identity passed 729 pairs. Jacobi, the product rule on $XU$ and the translation identity with even operator $\Gamma$ passed all 6,561 triples.

For a second finite control I used two fermion annihilators acting on the occupation states ordered $00,10,01,11$. The first sends $10$ to $00$ and $11$ to $01$. The second sends $01$ to $00$ and $11$ to minus $10$. Both kill the two remaining states. For each of the 81 two-by-two matrices with entries in $\{0,1,\mathrm i\}$ I took twice the corresponding row combinations as charges. Twice the matrix times its adjoint gives the momentum bispinor and half its trace gives $H$. The mixed and same-chirality laws, both energy traces and the sum of squared norms of the sixteen ordered products passed. The last sum equals $16\|Hx\|^2$ here. All 729 polarizations with $z,w$ in the same three-element set passed nilpotence and the self-adjoint square. Exchanging the cross coefficients failed 60 cases. These controls check signs and factors in finite dimension.

| Evidence | SHA-256 |
|---|---|
| [Xu v2](https://arxiv.org/abs/2612.20720v2) manuscript | 8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66 |
| Reviewed note | f5302fe9f9d02fe3b4e79691970c7ed90aa02b3b8b5a4683661a5721a2db3936 |
| Manifest | e5c500e26c91476370d2a76d1033a3de52951770bc1905946bf256af117fd600 |
| [Matching driver](FieldMatch/verify_match.py) | 692a756ad6a79e2e28a724a39d77e6b785be2a42c546d9a98307c4737d5f1b05 |
| Dry plan and replay inputs | 4246f6dc1f1287d7100803270e1a9d4ff4becac308e6bbac3431681c60cc895d |
| 38 direct logs, compact JSON of sorted pairs of module stem and SHA-256 | ed834100519a76cf43bf6e3ac3df99466fc561462ed3c2b7996104871d432c3c |

Signed by OpenAI Codex GPT-6 `/root/reflected_audit`, distinct same-family internal AI reviewer under Li Botao, 29 December 2026 UTC.
