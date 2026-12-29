# A common spectral cut from a single physical hook test

The main Lean theorem is [`XuGap.Sprint21.physical_uniform`](../XuGap/Sprint21PhysicalUniform.lean#L135). It acts on the original `ContinuumSector.tensorFamily`, the four derivatives `tensorGrad`, and the translation spectrum of each sector. It yields **one positive tolerance before the choice of energy**. If the actual global hook at one admissible energy passes that test, the same closed cutoff works for almost every fiber and the mixture.

The new transfer-order calculation uses $N\ge25$ and $N>2m$, where $m$ is the common high-energy growth order. On the original radius schedule the calculation gives $N\ge48$ and $N>2m$. The improvement comes from changing the test radius within the allowed family. It leaves the original energy intervals intact. The two upper estimates alone do not imply vanishing at any integer $N\le24$, even for positive increasing readings with strict initial smallness. This sharpness statement concerns those estimates only.

**Scope.** This is a conditional operator theorem. The adjoint-overlap construction, the selected disintegration and the physical small reading remain external inputs. No lattice gap, numerical mass, uniformity across couplings, independent scientific acceptance or U19 score change is claimed.

## Source and endpoint

The public pin is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. [SOURCES.tsv](SOURCES.tsv) lists the exact passages, Git blobs and SHA-256 digests. The relevant proof map is `CONTINUUM.md` lines 29–47 and 366–387 together with the formal README §2 and `COMPLETION.md` lines 7–30. The existing single-sector proof includes a dyadic exponent 24 and a zero-compression theorem. The public `PhysicalQuadratic.lean` fixes $N=\max(56,2m+1)$ and relaxes the tail before induction. The present proof uses the **unrelaxed** native `GradientSum.lean` lines 56–75. It does not call the single-sector gap theorem for a family of independently chosen cutoffs.

For the physical application, identify the supplied tensor labels with the Hermitian continuation of Sector (4), including the projected improvement $-3\varsigma/8$. The formal argument uses all 64 Cartesian labels and the weak identity on hook tests in the supplied stress system. Matching its current and coefficient to that continuation is part of the physical input. In each fiber define the following two norms.

$$
B(E)=\max_p\|D_p(E)\|,\qquad G(E)=\max_{j,p}\|i[P_j(E),D_p(E)]\|.
$$

Here $D_p(E)$ is the origin reading of the actual point form on the closed band. For $E\le1$, `physicalPoint_nested` gives $D_p(E)=P_E D_p(1)P_E$. These are bounded compressions. No boundedness of a full unsmeared point operator is required.

For the mixture, use one sigma-finite base measure, the same vector sections for every Borel set, and the disintegration of each global vector spectral measure. Require subtraction of representatives almost everywhere for each pair, a countable family of global vectors with dense values almost everywhere, and realization of their measurable restrictions (`FullSections` states restriction for all vectors). Require the global bounded unit-band hook $A_p$ to act on those sections by $D_{p,t}(1)$. Sectors Theorem 3 and its proof at lines 310–353 describe the intended physical setting. These registration properties have to be established on the selected construction.

Fix common nonnegative constants $S,K$ and growth order $m$. At the candidate energy $0<e\le1$, the almost-everywhere hypotheses of `Physical.Estimates` are the native stress system, self-conjugate tensor labels, `DyadicGrowth` with $K,m$ and the transfer split with $S$. The latter two inequalities are

$$
\|D_p(2^{j+1}u)\|\le K u^5 2^{mj}
\quad(0<u\le1,\ j\ge0),
$$
$$
 B(E)\le S\big(E^5 2^{-3q}+2^{2q} G(E)/E\big)
 \quad(0<E\le e,\ q\in\mathbb N).
$$

The theorem provides $\delta>0$ such that the **single** bound
$\max_p\|P_e A_p P_e\|\le\delta e^5$ implies, for $d=e/4$,

* $H_tP_{t,d}=0$, $P_{t,d}=P_{t,0}$ and $\operatorname{ran}P_{t,d}=\mathbb C\Omega_t$ almost everywhere, with $\|\Omega_t\|=1$.
* $P_d=P_0$ globally. A vector is fixed by $P_d$ exactly when its representative belongs to the fiber vacuum lines almost everywhere. The global projection can have rank greater than one.
* Every nonzero joint support point in the mixture and almost every fiber has $(p^0)^2-\|\mathbf p\|^2\ge d^2$. Forward support is built into `JointSpectrum`.

## Proof of the critical rate

Write $E_n=e(1+2^{-n})/2$, $h_n=e2^{-n-2}$ and $B_n=B(E_n)$. Select integers $a\ge2$, $N\ge25$ with $N>2m$ and $24a\le(a-1)N$. Set $C=2\,\mathrm{allCosts}(0)$ and $T=4\,\mathrm{allCosts}(N) K^2 4^N$. Choose an integer $k\ge0$ with

$$
W=2^k\ge 2^{12a} S\big(1+2(C+T)\big).
$$

Take $l=10k+2$, $Q_n=2^{l+an}$, $V_n=2^{l+(a-1)n}$ and $R_n=Q_n/e$. This is precisely the public radius with parameter $l+(a-2)n\ge2$, so $R_n>1$ and $R_n h_n=V_n/4$. The constants are fixed before $e$. The test tolerance is $\delta=(W^5 Q_0^{12})^{-1}$.

The physical stress bracket and the summable high tail yield

$$
G(E_{n+1})\le C(Q_n/e)^4 B_n^2+T Q_n^4 e^6/V_n^N.
$$

The order restriction $N>2m$ comes from two growth factors per high intermediate band. The elementary budget $W^{10}Q_n^{24}\le V_n^N$ holds since $10k\le(N-24)l$ and $24a\le(a-1)N$. Consequently the induction bound $B_n\le e^5/(W^5 Q_n^{12})$ gives

$$
G(E_{n+1})\le (C+T)e^6/(W^{10} Q_n^{20}).
$$

Choose the integer split $q=2k+4(l+an)$, so $2^q=W^2 Q_n^4$. Use $E_{n+1}^5\le e^5$ on the first term and $1/E_{n+1}\le2/e$ only on the second. Then

$$
B_{n+1}\le \frac{S(1+2(C+T))e^5}{W^6Q_n^{12}}
\le \frac{e^5}{W^5Q_{n+1}^{12}}.
$$

The split and induction require no positive lower bound on a hook reading, derivative norm or sector weight. Compression gives $0\le B(e/2)\le e^5 2^{-125k-24-12an}$ for every $n$, so $B(e/2)=0$. The formal contradiction proof divides by $B(e/2)$ only after assuming it is positive. At fixed $k$, the schedules $(2,48)$ and $(25,25)$ give factors $2^{-24n}$ and $2^{-300n}$ with the same initial tolerance, provided the respective growth and cost conditions hold. The second schedule increases its test radius faster. For any $N\ge25$ one can use $a=25$. At $N=25$ the high sum still requires $m\le12$.

The native proof calls `energy_vanish` using the same stress system at $0<e/4<e/2$, then `vacuum_range_mass`. The strict separation pays for the final transfer and protects the closed endpoint. The argument never moves the cutoff onto a potentially occupied mass shell.

## From one global reading to all relevant fibers

For a vector $v$, the vector-measure law on the whole space gives $\|v\|^2=\int\|v_t\|^2d\mu(t)$. The law on the half-space $p^0\le e$ and its complement detects exactly the vectors killed and fixed by each sharp cut. Apply it to $P_e v$ and $v-P_e v$. Subtraction of representatives then gives $(P_e v)_t=P_{t,e}v_t$ almost everywhere. This proves `cut_action` without an extra projection decomposition hypothesis.

For a decomposed bounded operator $T$ with $\|T\|\le b$, restrict a fundamental vector $v$ to each measurable set $U$ and apply the global bound. This gives
$\int_U\|T_t v_t\|^2d\mu\le b^2\int_U\|v_t\|^2d\mu$.
The set-integral comparison theorem gives the pointwise inequality almost everywhere. Intersect over the countable fundamental family and use continuity. The converse follows by integration. Apply this equivalence to both-sided compressions for finitely many tensor labels. This is `hook_norm_iff`. Only the chosen energy is needed, so exceptional sets depending on other energies are harmless.

For the global support, the forbidden set $\{p\ne0:(p^0)^2-\|\mathbf p\|^2<d^2\}$ is open. Each fiber vector measure gives it zero mass by a countable null cover of the complement of joint support. The disintegration formula therefore kills it for every global vector. Apply the same formula to $(0,d]$ to identify the closed global cut, and to $(0,\infty)$ to characterize its fixed vectors. No global boost hypothesis or mixture vacuum uniqueness is needed.

## Obstruction at order 24 and below

[The counterexample](../XuGap/Sprint21OrderObstruction.lean) uses transitions between one-dimensional channels of energies $t-t^3$ and $t$ for $0\le t\le1$. Put amplitude $t^8$ in the off-diagonal block. With both energy gates at $E$, the norm is $t^8$ for $t\le E$ and zero otherwise. The energy commutator has norm $t^{11}$ on the same set. Both maxima occur at $t=E$ for $0<E\le1$. Thus $B(E)=E^8$, $G(E)=E^{11}$ are genuine block norm profiles. The numerical obstruction is independent of whether these channels come from a local theory.

The split holds with $S=1$ for every real $u=2^q>0$ by separating $Eu\le1$ and $Eu\ge1$. Write $x=E_{n+1}$ and $y=E_n$. For every $Q\ge1$, $0<V\le Q$ and $N\le24$,

$$
x^{11}\le16(Q/e)^4 y^{16}+Q^4 e^6/V^N.
$$

If $xQ^4\le1$, then $x^{11} V^N\le Q^4 x^6(xQ^4)^5\le Q^4 e^6$. Otherwise multiply $x^{11}$ by $xQ^4(2x/e)^4\ge1$ and use $x\le y$. The formal example computes the maxima of individual transition norms for $0<E\le1$. Its numerical bounds hold simultaneously for $Q\ge1$ and $0<V\le Q$, including adaptive choices in the stated schedule. They preclude a general vanishing argument from those two inequalities alone at integer orders through 24. The example makes no assertion about realizability by a local stress system.

## Check of the fixed-schedule comparator

The original scalar majorization after optimizing the split has the form

$$
 b_{n+1}\le c L^{12/5}2^{24n/5}b_n^{6/5}
 +c_N L^{(12-3N)/5}2^{(24-3N)n/5},\qquad b_n=B_n/e^5.
$$

For $c,c_N>0$ set $w_n=2^{120}c^5L^{12}2^{24n}b_n$. Substituting gives
$w_{n+1}\le w_n^{6/5}+D s^n$ with $D=2^{144}c^5c_NL^{(72-3N)/5}$ and $s=2^{(144-3N)/5}$. At $N=48$ the forcing is constant. The derivative of $x-x^{6/5}$ changes sign at $x_*=(5/6)^5$, giving the maximal constant forcing $x_*/6=3125/46656$ for a bounded invariant interval starting at zero. This proves the numerical fixed-point statement in the 1757 report. Equality iteration above that forcing cannot have a finite limit, since the map lies strictly above the diagonal.

For $N<48$ and a positive start, take $b_{n+1}$ equal to the smaller of $b_n$ and its scalar majorant. Then $w_{n+1}=\min(2^{24}w_n,w_n^{6/5}+D s^n)$. Eventually $Ds^n\ge2^{144}$. As long as $w_n<2^{120}$ the minimum then gives $2^{24}w_n$. Above that level $w_n^{6/5}\ge2^{24}w_n$, so the same branch continues forever. Thus the original numerical reading becomes a strictly positive constant, despite monotonicity and an arbitrarily small positive start. This argument fixes $L$ for the whole scalar sequence. It cannot rule out use of a different allowed $l$ at each step of the physical bracket. This paragraph is an analytic check of the candidate comparison. The formal counterexample above addresses the stronger quantifier over all radii.

## What remains physical

A single sufficiently small uniform coefficient suffices. The constant in a bare $O(E^5)$ estimate may be too large. The fixed schedule does not constrain all radius choices. The original qualitative route still uses the fixed-unit limit, the null-aperture estimate and the rescaled local-square argument.

The remaining work is to construct the selected interacting fields on the original common measure, supply their charges and stress system, identify the actual hook and its action on the unit band, prove the common growth and transfer estimates, and supply the uniform small reading at one admissible energy. The sector family in this theorem is given. The formalism allows an arbitrary sigma-finite measure, so a physical application must also register the selected probability space. The official unconditional `XuGap.ActualLatticeMassGapStatement` still requires the construction and independent review specified by the completion rule.

## Module map and verification

The 47 theorem declarations are in `XuGap.Sprint21`. The dependency order for the eight modules is as follows.

| Module | Interface |
| --- | --- |
| [CriticalRadius](../XuGap/Sprint21CriticalRadius.lean) | `critical_rate`, `limit_zero` on the unchanged public bands |
| [WardRate](../XuGap/Sprint21WardRate.lean) | Exact radius substitution and `hook_rate` from `SmearedWard` |
| [CommonCut](../XuGap/Sprint21CommonCut.lean) | `common_cut` and `common_positive` with `ResolvedWard` |
| [SpectralMixture](../XuGap/Sprint21SpectralMixture.lean) | `mixture_at` on a supplied vector-measure disintegration |
| [LocalizedNorm](../XuGap/Sprint21LocalizedNorm.lean) | `op_norm_iff`, `hook_norm_iff` and the single global test |
| [RegisteredCut](../XuGap/Sprint21RegisteredCut.lean) | `cut_action` and the alternative `registered_test` using `ShellControl` |
| [PhysicalUniform](../XuGap/Sprint21PhysicalUniform.lean) | `physical_uniform` via the original stress bracket and energy argument |
| [OrderObstruction](../XuGap/Sprint21OrderObstruction.lean) | `Obstruction.maxima`, `Obstruction.quadratic_all` and `Obstruction.obstruction` |

The native route uses the common split estimate on the actual physical gradients. The alternative orbit route derives that split from a translated shell and primitive via `interpolate`, with common upper bound $S\ge\max(8K_{\rm shell}/7,4\,\mathrm{moment}(p))$. It uses the general `SmearedWard` and `ResolvedWard` interfaces. In either route, the chosen $N$ specifies the order used in the intermediate-energy sum. The sources still use smooth tests. This calculation does not replace the entire physical theory by finite-order differentiability assumptions.
