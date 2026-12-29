# U03 review of the period sum, vacuum division and delayed heat comparison

**Verdict.** The deductions in Sprint22 hold under their displayed hypotheses. They cover the true periodic mesh, the integrated quotient with a common scalar compensation, and the four-axis estimate from elementary heat cuts. The proofs leave the identification and estimates of the actual marked arrays as inputs. Sprint23 supplies a finite regular intersection gas inside this construction. Its inverse acts before the final vacuum pairing. The two packets do not establish the full regulator-to-flow theorem.

Three English revisions are included.

* [Regular logarithm](REGULAR.md) gives an absolutely convergent expansion with a recorded cover for **each connected monomial**. It supplies Sprint22 rows for the regular mixed term, including transport, and estimates the correction for each fixed excluded packing. It gives a sufficient extra cover weight for a further step and a finite gas showing the limit of the original rooted hypotheses.
* [Integrated divisor](DENOMINATOR.md) proves a simultaneous, weaker all-depth floor at almost every target and a constant deficit for prescribed samples after joint period selection. It gives a terminal vector estimate that allows the packing itself to change, identifies when a tilted probability calculation works, and records all onset conditions.
* [Heat comparison](HEAT.md) derives the cuts from the cited heat and buffer statements and reduces the quantitative comparisons to the initial tile and reachable full arrays. It keeps the cost of vacuum division at its actual resolution and the separate error of returning to microscopic marks.

All names such as **Scalar**, **Target** and **AP Radius** refer to the corresponding rows of [SOURCES.tsv](SOURCES.tsv). The public revision is efbafbcb5022c49b38caa9f1a00ebfb419678dd5. The pinned analytic statements are inputs.

## 1. Period and scalar subtraction

AP Target 31–68 fixes the four minus signs, $d=3^i$, $m_s=a_s^{-1}=n_0L^s$ and the axis cardinality $p=d m_s$. The physical tests lie in one fixed box. The growing calibration profile is outside this argument. Connected 45–88 and Tests 44–90 retain the projected anchors and the parents of all original arguments. Preserve the source order, spin lifts and the common evaluation of centered differences. The arithmetic of the periodic sum needs no invariance of a reading under translation.

**Mesh.** In Sprint22PeriodMesh 16–93 a nonzero evaluated fee in shell $n$ has, in each coordinate, a lift satisfying
$$
 |(x+kp)/m_s-y|\le C(1+n),\qquad |y|\le B .
$$
Round the two upper bounds $B,C$ up to integers. Then $|x+kp|\le(B+C)m_s(1+n)$. The cardinality of the residue image is bounded by the length of the integer interval, including both endpoints. Hence there are at most $[2(B+C)+1]^4m_s^4(1+n)^4$ possible roots, even for intervals winding more than once. Only the fee is localized. The input cost can be positive at every root.

**Summation.** Sprint22LocalizedCover 11–20,49–121 applies the nonnegative rooted prefix estimate with upper endpoint $n+1$ to get $c(o,n)\le E e^{-2n}$. The evaluation contributes at most $A(1+n)^4$. The two polynomial losses satisfy $(1+n)^8e^{-2n}\le8^8e^{-n}$ by $1+n\le8e^{n/8}$. Thus for $h\ge0$ integral the tail is bounded by
$$
 H m_s^4 A E e^{-h},\qquad
 H=[2(B+C)+1]^4 8^8/(1-e^{-1}).
$$
The geometric majorant proves absolute summability before exchanging the shell and finite site sums. Sprint22TerminalRows 12–33 extends this to a complete normed space by norm domination.

**Taylor remainder.** Scalar 13–51,55–74,89–113,138–200,202–226 subtracts the whole degree-one scalar and uses a single central point and total Taylor order at most three for a short higher-degree entry. A long entry has zero subtraction. In that case $(1+n)\rho_s$ is bounded below, which justifies the same fourth-order upper estimate. The counterterm acts in the exponent before coefficient extraction. The missing-mask term of Local 362–386 stays in the array. The physical radii leave $2^{-k}L^{-2ks/5}$ at degree $k\ge2$. The factor $(1+k)^4 2^{-k}$ is bounded since its successive ratio tends to $1/2$. Its pair value is $81/4$. With the rooted input of Scalar (2), Sprint22ScalarTail 19–61 therefore uses exactly
$$
 4-36/10-4/5-1/25=-11/25,\qquad
 \sum_{t\le s<N}\mathrm{bill}_s
 \le Hn_0^4TW\frac{L^{-11t/25}}{1-L^{-11/25}}.
$$
The starting scale $t$ is independent of the torus side $d$. The exponent balance assumes the estimates on the actual subtracted entries. It cannot justify the same bound for the original unsubtracted scalar.

**Two separated profiles.** Sprint22TwoMarkCluster 14–58 permits a different separating coordinate and different lifts for every entry. Subtract the two displacements and use the gap at the difference of their windings. This gives $n\ge\delta\mu^s/(2C)-1$. For profiles in the stated box, $d\ge2B+\delta$ protects an ordinary coordinate gap against every nonzero translate by Sprint22PeriodEstimate 15–30. The nonnegative ceiling in the shell tail costs at most $e\exp[-\delta\mu^s/(2C)]$. With $E=\varepsilon G^s$, $A=1$, the successive multiplier of the remaining scale terms is
$$
 (L^4G)\exp[-\delta(\mu-1)\mu^s/(2C)] .
$$
It is eventually at most $1/2$ for $\mu>1$, also when $G=0$ by multiplication without division. This verifies Sprint22TwoMarkCluster 60–110 for any finite scale set. Tests (1) gives the intended $\mu=L^{19/20}$ once the support data have been established. Super 416–424 still needs the recursion giving the small marked input. A fixed pair and an array of profiles in every tile have different counting hypotheses.

## 2. The connection between the two packets

The common polynomial in Sprint23CommonLog 13–44 gives, with notation as in [REGULAR](REGULAR.md),
$$
 L_{12}=\sum_j b_jR_{X_j}
 +\sum_{j,i}p_jq_i
 \left({\bf1}_{X_j\cap X_i=\varnothing}R_{X_j\cup X_i}-R_{X_j}R_{X_i}\right).
$$
This follows by selecting two distinct compatible members in the numerator and differentiating the inverse as well. The diagonal pair contributes the negative product. Lines 50–84 subtract the first sum in the estimate on the birth. Sprint23AbsolutePairs 74–104 takes absolute values over both partners but leaves the unmarked chains collected inside the kernel. Sprint23RecordedStep 39–47,57–81 uses an exponential on the recorded union of balls **inside** the coefficient norm, in addition to the outer rooted weights. Supplying a stamp alone proves neither coverage nor that both weights were paid.

For the application to Sprint22, [REGULAR §§1–5](REGULAR.md) instead expands the regular logarithm in individual activity variables. With exponent-two budgets on the common post-Wick roster, a small unmarked hit sum and actual incidences, the weighted absolute cost of the mixed terms at one anchor is bounded by
$$
 g_b+(4800 C_h/u)g_p g_q
$$
at exponent $1/2$ on the sum $w$ of the occurrence covers. Binning by $\lfloor w/4\rfloor$ gives exactly the summation weights of Sprint22, with a fixed enlargement of its distance constant. All physical decisions are taken before binning. If the resulting budget is bounded by $K_*\varepsilon G^s$, this supplies the corresponding regular contribution to the separated period estimate with gain $K_*\varepsilon$. Connectivity provides both lifts. The calculation uses no second distance weight. The conclusion includes countable rosters and arbitrary deletion of activities meeting a fixed set. REGULAR (5) handles changes of coefficients on an aligned roster under weighted norm convergence. Integrand 214–296 places this operation after the Wick sum on a common history.

## 3. Quotient and heat checks

Sprint22TerminalRows 41–66 uses the ordered product $c+\mathrm{phase}\,uv$ on a single ket, with one gain in $c$ and in $u$. Sprint22CompensatedPair 17–71 cancels a numerical scalar against its own integrated vacuum and pays $2e^{bV_0}$ for the remaining absolute majorant. This requires the same compensation and the same $M$ as the half-floor. The equalities for the physical numerator and denominator, the operator decomposition, and the bound on the ket remain hypotheses in Sprint22PeriodEstimate 41–75. The vector argument of [DENOMINATOR §2](DENOMINATOR.md) also works for a marked packing with a vanishing empty member. It starts from an absolute sum over branches. The Hilbert space extension there allows direct use of the existing integral lemma without dividing by that member.

The selected lower bound is eventual at each retained period on one common depth sequence. Sprint22SelectedCutoffs 61–62 asks for the estimate at every selected index satisfying the floor. If the marked estimate has its own onset, use the finite intersection argument of lines 31–50 as detailed in [DENOMINATOR §4](DENOMINATOR.md). The new all-depth bound in §1 has a logarithmic loss, and the extra constant-deficit samples use a joint selection. Neither assertion changes the quantifiers of the original half-floor.

Sprint22SlabRun 15–95, Sprint22ReflectedAxis 14–83 and Sprint22FourAxisHeat 60–118 derive the occupation inequality from the elementary heat cuts. OriginalU06ChessboardSlab851 7–18 starts from the already raised estimate. The descending run argument works on even circles with odd factors. It uses cyclic equivalence of masks without equating the readings of different decorations. Sprint22DelayedHeat 19–80 and Sprint22BirthDelay 12–110 correctly allow different normalized physical and heat readings. The latter proves the comparison delay at fixed period. The separate division, geometry, $s<t<N$, and microscopic return thresholds must still be imposed. [HEAT §§1–4](HEAT.md) gives the comparison and the smaller set of quantitative hypotheses.
