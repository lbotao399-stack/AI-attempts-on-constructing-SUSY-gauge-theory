# Original signed single-conditional AP Haar pilot (not ambient)

This is an actually executed, exact original one-link conditional. It is **not** the proposed \(N_s=2,N_t=12\) two-boundary retained H experiment, not the accepted padded Ward current, and not evidence for a native score increase. In particular one frozen spatial-history conditional cannot substitute for an actual full gauge-integrated half-bridge, and the active temporal link here is not a retained spatial gauge-cell coordinate.

## Exact setup and score-safe scope

Spatial extent \(N_s=1\) in each periodic direction and temporal length \(N_t=12\); original antiperiodic Majorana sign on the bond \(11\to0\), standard oriented skew \(A=C D_W\) in adjoint SU(2), original real bare mass \(m=-1/2592\), and any fixed \(\beta\), in particular \(\beta=4\log 12\). On ten slices hold the actual noncommuting links \(U_1=(63,16,0,0)/65\), \(U_2=(63,0,16,0)/65\), \(U_3=1\). On slices 5 and 6 all three spatial links are identity. All time links are identity except the actual middle bond \(5\to6\), whose whole SU(2) Haar domain is integrated. Its three temporal Wilson plaquettes are exactly identity for every pivot link, so **the complete Wilson factor is constant on this original conditional**, with \(S_W/\beta=3507720/17850625\) in the \(1-\operatorname{ReTr}(U_p)/2\) convention. It is retained in both numerator and denominator, not omitted from a varying law. The Pfaffian is computed on the entire 144-dimensional Grassmann system, with no light-plane projection or determinant square root.

The actual gauge-invariant local mark is \(F=\sum_a B_{12}^a\,\lambda_{+,1}^a\) using the average anti-Hermitian part of the four oriented spatial clovers and a real fixed upper spin polarization in the bond-reflection convention of X3_SINGLE_MAJORANA_BOND_REFLECTION.md. In these slices the clover is exactly color-3 with signed scalar \(2032128/17850625\). At plus-side times 4, 3, 2 its true reflected partner under \(t\mapsto11-t\), \(\Theta\lambda=C\gamma_4\lambda(\vartheta t)\), is respectively at 7, 8, 9, with a minus lower spin. The separations 3, 5, 7 are noncontact and bond-reflection legal; no claim is made of an even-clock canonical \(T\mathcal LT\) observable or of an unverified Euclidean-to-canonical source identity. Matrix minors use the physical ordered \((\Theta F)F\) pairing. They are evaluated directly as augmented skew Pfaffians, including at zeros, rather than as a Wilson-only expectation of an inverse. The reference \(q=1\) has positive oriented Pfaffian: its full native temporal slice transfer is palindromic, has no AP zero continuously to positive mass, and fixes the conventional orientation. Signs at all other pivot values are kept.

## Exact calculations and two independent integration methods

Scale the raw skew matrix to Gaussian integers by \(L=2\cdot4225\cdot2592=21902400\). Fraction-free skew elimination removes the pivot-independent hard block exactly and keeps the 12 active coordinates (two matching spin channels each with three color rows per end) plus the source borders. The augmented Pfaffian Schur factor is \(u^T A_\text{scaled}^{-1}v\), so the physical normalized two-point function includes the exact factor \(L\) and the squared clover coefficient. In dense terms the denominator is \(e^{-S_W}L^{-72}\int\operatorname{Pf}(A_\text{scaled})\,dq\); the numerator is \(e^{-S_W}L^{-71}(2032128/17850625)^2\) times each signed integrated source border. Both use original normalized full Haar and the same orientation.

* Primary direct polynomial replay keeps all nominal degree-12 quaternions of the active block. Every Pfaffian/cofactor term can use at most six variable pairs, each quadratic in the four quaternion entries. The exact 1,820-point integer simplex Newton interpolation integrates the resulting polynomials by the known Haar moments on \(S^3\). The off-sphere points are only polynomial evaluation nodes of the homogeneous quadratic adjoint expression, not alternative gauge fields. Four off-grid raw comparisons against direct reduced Pfaffian evaluation check the interpolation.
* Independent integration replay uses only the 24 on-sphere vertices of the 24-cell: eight signed coordinate vectors and sixteen signed \((1,1,1,1)/2\). All degree-four moments match SU(2) Haar exactly (odd symmetry, \(q_i^2=1/4,\ q_i^4=1/8,\ q_i^2q_j^2=1/24\)). Because the temporal update is two *matching* spin channels of \(R(q)\in\mathrm{SO}(3)\), expansion in selected variable edges groups by same-channel minors. A minor of an \(\mathrm{SO}(3)\) matrix is constant in degrees 0 and 3 or linear in \(R\) in degrees 1 and 2. The product of two channel minors is therefore at most quadratic in \(R\), hence degree four in \(q\) on the sphere. Mark borders are disjoint from the active pivot bond so this argument also covers all three numerators. Spatial self-links in the frozen matrix do not change the support/structure of the single varied temporal bond. The 24-cell averages equal the exact degree-12 Newton averages **as Gaussian integers/rationals for all four raw observables**, not just as decimals.

## Executed result

\[
 \frac{\int\operatorname{Pf}(A_\text{scaled}(q))\,dq}
          {\operatorname{Pf}(A_\text{scaled}(1))}
 =0.4243966195070082938351\ldots
\]

| Reflected separation | Exact Haar covariance (decimal truncation) | Same fixed exterior, \(q=1\) only |
|---:|---:|---:|
| 3 | 0.0003393050378166441824 | 0.0030370513101883645091 |
| 5 | 0.0001473956601715128864 | 0.0009885864390765286760 |
| 7 | 0.0002002270726590232088 | 0.0004601769450414245508 |

The values are distinct reflected source pair placements on this nonstationary conditional, so their nonmonotonicity is not a test of translation-invariant ambient transfer convexity. Pointwise and integrated denominators differ substantially: replacing the full Haar conditional by the fixed reference would change both numerator and normalization even here. These are physical conditional diagnostics; no higher \(N\) scaling or ambient sign conclusion follows.

Saved exact replays:
- check_X3_native_single_conditional_AP_haar.mjs, full nominal-degree interpolation.
- check_X3_native_single_conditional_AP_haar_24cell.mjs, 24-cell degree-four certificate.

## Quantitative continuation to actual two-boundary atoms

First move the variable to an **original spatial** boundary link in \(N_s=1\), where its conjugacy trace is gauge invariant, with a noncommuting neighboring spatial link so the clover trial is nonzero and separated time marks. Use an unnormalized curvature–gluino frame or a certified bounded regularizer with its exact thermal metric. The true Wilson factor is then a nonconstant bounded polynomial exponential of the pivot quaternion; keep it through exact truncated power series with explicit uniform remainder and Haar moments, not by reusing the constant-Wilson result above. Coarse atoms cut in the invariant link trace can be integrated using conditional \(q_0=x\) and \(\sqrt{1-x^2}\,\mathrm{SU}(2)\) sphere direction (uniform \(S^2\)), so with fixed-degree polynomial marks their moments become one-dimensional beta-type integrals. If the curvature mark touches the pivot, re-derive its extra polynomial degree rather than apply the temporal disjoint-mark 24-cell rule. For the two-cell experiment the minimum physical raw observables are the two native cell masses plus inactive mass, three symmetric within/among-active two-mark traces, and the true padded-current mixed overlaps. Only after comparing the canonical marked algebra to the literal AP Euclidean minors should they be called an \(H_F\) input.

At \(N_s=2,N_t=12\) the original skew matrix grows from \(144\) to \(1152\) rows. One disjoint temporal pivot still has rank support 12 and 24-cell Haar once its fixed environmental Wilson weight is shown constant; two disjoint such pivots require \(24^2=576\) product nodes, while exact fixed-field elimination needs sparse/Fourier or modular-CRT machinery rather than the dense prototype. Product integration of all spatial and temporal Haar links is not the same computation and was not run. At the project cutoff \(N\ge36\) none of these finite diagnostic conditional values replaces the original integrated criterion.

## Machine-readable exact numerators

Each row below is `[integer numerator, integer denominator]` before multiplying the common Wilson and Grassmann-scale factors. Order is denominator, then marks 3,5,7. All imaginary parts are exactly zero.

```json
[
  [
    "202105912527263275344256477980658774975911471687395823921800115210512077732990118490153896070201045047416613473788535024155902572278791652679886314952747757254768968818810830574569099648522022370661560389939040171206364410815910197089765184050136334793516918063823636295794256775068100589234469956196484094170474357313984667665595415219956184695257468484573580823437109165164706030462678189180131984044038819415450449784195455844928674511254929179022576473954269474646919680000000000000000000000000000000000000000000000000000000000000000",
    "1"
  ],
  [
    "241591891414381567325050917457210697804278541754813471952253911109144997563184062602067681621641018583306366697882921817327165749697498769732599992068040024114286052911696052058252498843184640208216511392520113576488112193414833209192837601927674630022629153433954368184016308323482295228666847174269504196844463228605745669692771065348924868927530058801121441831034199552158302403835062199759309202735470577863921817736041841865204889302359748779498761871787504435200000000000000000000000000000000000000000000000000000000000000",
    "1"
  ],
  [
    "104948622502770406014357645506307878740491484636211148973613224090179945348426019760130602001952962678783137485578747647333910278555887792509991130767831962038997564180792578484938461852404454117795923076388165780250428022765057284160767676285355078711571551445425888693369243599238213503521386509441623703136944100350038228219287366036065637137210314683189253214559348842465271530238558070944498826429863448079755729232588910683158862055183910148445418974083022848000000000000000000000000000000000000000000000000000000000000000",
    "1"
  ],
  [
    "142565632114777091692078914315001530366815175067009777910185177266818588965642582429539902036695214038530280175165584043526190514546336014204639005390814961781055547278072268193789221663993556567304000400601948110746580126678401913776507779025986550536978979877176723051408999545809755645171354894192461923218733123708559034194235674147924895095678331381051957212189887537623036663410731124665217350809289311091601963735551839502569723076611884854386700077548699648000000000000000000000000000000000000000000000000000000000000000",
    "1"
  ]
]
```

Independent full-matrix check: `check_X3_native_single_conditional_AP_full_matrix.mjs` re-evaluates the complete original-order 144/146 Gaussian-integer Pfaffians (no shared hard Schur reorder) at three exact Haar nodes, including one with half-integer quaternion coordinates, and passed all 12 exact equalities against the reduced implementation.

The two full-sphere rules and direct 144/146 original-order checks make this an exact fixed-exterior single-link diagnostic, not the ambient/native padded H measurement.