# Joint ultraviolet energy–momentum law of the October trace

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

**The measured transform.** Take either the selected $SU(2)$ table or the unselected table $S$, with the stress trace centered in that table. Write $C(t)$ for its two-point value at positive Euclidean time separation $t$. In its OS chamber, $v_s$ is the state of the centered trace inserted at time $s/2$. Its squared norm is $C(s)$. The chamber translations $U(x)$ in the three spatial coordinates commute with the self-adjoint heat semigroup $E(t)=e^{-tH}$, $H\ge0$. The source constructs their joint projection-valued measure and uses the Fourier sign $\exp(+i\mathbf p\cdot x)$, with no $2\pi$ factor. Denote the normalized law at $v_s$ of the scaled joint momentum $q=(q^0,\mathbf q)=s(p^0,\mathbf p)$ by $\nu_s$; the time coordinate is the source's last Euclidean coordinate. [Chamber][chamber] · [Joint measure and nonnegative energy][joint] · [Fourier convention][plane] · [Trace state and centering](uv_trace_heat_review.md)

For $r\ge0$ and a real spatial displacement $u\in\mathbb R^3$, the raw words for the matrix entry have displacements $-s/2$ and $s/2+sr$ in time and $su$ in space. The reflected raw label projects to the same centered trace in both chambers. Orthogonal covariance of the quotient field and translation invariance reduce the displaced scalar correlator to its time-axis value. The published selected radial proof uses orthogonal reflection to align the separation. Its two table-specific inputs for $S$ are `Locals.motion` and the unselected hierarchy's translations. Thus
$$
\int e^{-r q^0+i\mathbf q\cdot u}\,d\nu_s(q)
=\frac{\langle v_s,E(sr)U(su)v_s\rangle}{C(s)}
=\frac{C\!\left(s\sqrt{(1+r)^2+|u|^2}\right)}{C(s)}
\longrightarrow \big((1+r)^2+|u|^2\big)^{-4}.
$$
The last step uses $s^8\log^2(1/s)C(s)\to9/\pi^4$ in the appropriate table. [Scalar radial proof][radial] · [Unselected rotation laws][motion] · [Reflected quotient][adjoint] · [Connected coefficient in either viewer][coefficient]

**Explicit inverse transform.** In Lebesgue measure $dq^0\,d^3\mathbf q$, the probability density is
$$
\frac{1}{1536\pi}\,e^{-q^0}
\big((q^0)^2-|\mathbf q|^2\big)^2\,
\mathbf 1_{q^0\ge |\mathbf q|}.
$$
At energy $h=q^0$, the raw spatial integral of the quadratic weight is
$$
4\pi h^7\int_0^1 v^2(1-v^2)^2\,dv
=4\pi h^7\left(\frac13-\frac25+\frac17\right)=\frac{32\pi}{105}h^7.
$$
Integration against $e^{-h}$ gives $1536\pi$. For a direct joint transform calculation set $a=1+r$ and $k=|u|>0$. The spatial sphere integral is $4\pi\sin(kp)/(kp)$ at radius $p$, and
$$
\int_p^\infty e^{-ah}(h^2-p^2)^2\,dh
=e^{-ap}\left(\frac{8p^2}{a^3}+\frac{24p}{a^4}+\frac{24}{a^5}\right).
$$
By $\int_0^\infty e^{-(a-ik)p}p^j\,dp=j!(a-ik)^{-j-1}$, the desired normalized transform equals
$$
\frac{1}{384k}\operatorname{Im}\!\left[
 \frac{48}{a^3(a-ik)^4}
+\frac{48}{a^4(a-ik)^3}
+\frac{24}{a^5(a-ik)^2}\right]
=\frac{1}{(a^2+k^2)^4}.
$$
Continuity gives the value $a^{-8}$ at $k=0$.

**Tightness and identification.** The energy marginals converge to the unit-rate Gamma law of shape eight. At $r=0$, the spatial characteristic functions converge pointwise to $(1+|u|^2)^{-4}$, continuous at the origin with value one. The Fourier continuity theorem gives tightness of the spatial marginals. The union bound on the complements of compact products gives joint tightness along every sequence $s\downarrow0$. Only $q^0\ge0$ entered this argument. [Source support statement][joint]

Every subsequential limit has the displayed joint transform, whose tests are bounded and continuous on $[0,\infty)\times\mathbb R^3$. For fixed $u$ integrate the difference of two candidate measures against $e^{i\mathbf q\cdot u}$, leaving a finite complex measure in $q^0$. Its Laplace transform vanishes at every nonnegative integer. Under $q^0\mapsto e^{-q^0}$ every polynomial moment vanishes; polynomial density on $[0,1]$ makes that complex measure zero. At every energy Borel set the difference of the restricted spatial measures now has zero Fourier transform, hence vanishes. Product sets determine the joint measure. This proves joint weak convergence in both chambers and forward-cone support of the ultraviolet law.

**Identification with the submitted selected spectrum.** Let $\mu$ be the original Wightman stress-trace measure of the selected witness. The source proves positivity, Lorentz invariance, forward-cone support, finiteness of $e^{-a p^0}\mu$ for every $a>0$, and $C(a)=\int e^{-a p^0}\,d\mu$. These give its full selected spatial transform. For a spatial unit vector $n$ and real $|b|<a$, a real Lorentz boost yields
$$
\int e^{-a p^0+b n\cdot\mathbf p}\,d\mu(p)=C\!\left(\sqrt{a^2-b^2}\right).
$$
For complex $b$ in $|\operatorname{Re}b|<a$ the left-hand side is holomorphic: on each compact substrip all derivatives are bounded by an integrable multiple of $e^{-\epsilon p^0}$ for some $\epsilon>0$. The Laplace representation makes $C$ holomorphic on the right half-plane. Also $\operatorname{Re}(a^2-b^2)=a^2-(\operatorname{Re}b)^2+(\operatorname{Im}b)^2>0$, so the principal square root has positive real part. The identity theorem permits $b=i|x|$, proving the spatial Fourier identity at every $a>0$. Taking $a=(1+r)s$ and $x=su$, the already-proved Laplace–Fourier uniqueness gives the *finite-$s$* identity of measures
$$
\nu_s=\frac{(p\mapsto sp)_*(e^{-s p^0}\mu)}{C(s)} .
$$
Thus the comparison identifies the submitted measure beyond its energy marginal. [Physical spectral measure, boost and Laplace identities][physical] · [Source damping][damp]

For each compactly supported continuous test $f$ on four-momentum, $e^{q^0}f(q)$ is bounded and continuous. Undoing the tilt gives
$$
\begin{aligned}
&s^8\log^2(1/s)\int f(sp)\,d\mu(p)\\
&\qquad=s^8\log^2(1/s)C(s)\int e^{q^0}f(q)\,d\nu_s(q)\\
&\qquad\longrightarrow
\frac{3}{512\pi^5}\int_{q^0\ge |\mathbf q|}f(q)\big((q^0)^2-|\mathbf q|^2\big)^2\,dq^0\,d^3\mathbf q .
\end{aligned}
$$
The constant is $(9/\pi^4)/(1536\pi)$. The submitted selected theorem also treats Schwartz tests. The direct weak-probability argument above proves the displayed compact-test convergence. For $S$, the chamber heat identity relates its unscaled unnormalized spectral measures at times $s,t$ by $e^{-(t-s)p^0}$ for $t>s$. It therefore defines one locally finite untilted *chamber* measure, and the same compact-test calculation applies to it. The Wightman identification above uses the source's selected witness. [Submitted compact and Schwartz limits][scaling] · [Chamber measure damping][damp]

**Finite-scale cone and Lorentz symmetry of the unselected trace.** Let $\rho_a$ be the *unnormalized, unscaled* joint chamber spectral measure of $v_a$ in $S$. For $t>a$, the relation $v_t=E((t-a)/2)v_a$ and the source damping theorem give $d\rho_t=e^{-(t-a)p^0}d\rho_a$. Hence $d\mu=e^{a p^0}d\rho_a$ is independent of $a>0$, is locally finite, and initially has the known support condition $p^0\ge0$. It satisfies $C(a)=\int e^{-ap^0}d\mu$. In particular $C$ is decreasing on the positive axis and holomorphic for $\operatorname{Re}a>0$ by local exponential domination. Everything below uses this measure of the unselected OS trace state. [Joint positive energy][joint] · [Damping identity][damp]

Fix $a>0$, a spatial unit vector $n$, and let $\xi=n\cdot\mathbf p$ under the probability $e^{-ap^0}d\mu/C(a)$. At real $t$ the characteristic function $\phi(t)$ of $\xi$ is $C(\sqrt{a^2+t^2})/C(a)$ by the displaced Gram identity. The right-hand side gives a holomorphic extension of $\phi$ to $|t|<a$, because $\operatorname{Re}(a^2+t^2)>0$ there. The real characteristic function is even, so the law of $\xi$ is symmetric by Fourier uniqueness.

For integer $k\ge1$, nonzero real $t$, and the shift $(T_t\phi)(v)=\phi(v+t)$, the exact finite-difference identity is
$$
\mathbb E\left[\left(\frac{2\sin(t\xi/2)}t\right)^{2k}\right]
=\frac{(2-T_t-T_{-t})^k\phi(0)}{t^{2k}}
\longrightarrow (-1)^k\phi^{(2k)}(0).
$$
The equality follows by expanding $(2-e^{it\xi}-e^{-it\xi})^k$; Taylor expansion gives the limit since $(2-e^z-e^{-z})^k$ has leading term $(-1)^kz^{2k}$. Fatou's lemma first yields $\mathbb E|\xi|^{2k}<\infty$. Then $|2\sin(t\xi/2)/t|^{2k}\le|\xi|^{2k}$ and dominated convergence give $\mathbb E\xi^{2k}=(-1)^k\phi^{(2k)}(0)$. For real $|b|<a$, monotone convergence of the even Taylor sums and symmetry now give
$$
\begin{aligned}
\mathbb E e^{b\xi}
&=\mathbb E\cosh(b\xi)
=\sum_{\substack{k\ge0\\\mathrm{even\ Taylor\ orders}}}\frac{b^{2k}}{(2k)!}\mathbb E\xi^{2k}
=\phi(ib)=\frac{C(\sqrt{a^2-b^2})}{C(a)}.
\end{aligned}
$$
The finite value of the series follows from holomorphy in the disk. This establishes integrability of real spatial exponential weights before using any cone condition.

For a real vector $w$ with $|w|<a$, the substitution $b n=w$ gives
$$
\int e^{-\lambda(a p^0-w\cdot\mathbf p)}\,d\mu
=C\!\left(\lambda\sqrt{a^2-|w|^2}\right)
\le C\!\left(\sqrt{a^2-|w|^2}\right)\qquad(\lambda\ge1).
$$
Positive mass on $a p^0-w\cdot\mathbf p\le-\epsilon$ would make the left-hand side at least $e^{\lambda\epsilon}$ times that mass. Thus $a p^0-w\cdot\mathbf p\ge0$ almost everywhere. Take $a=1$ and intersect the full-measure sets for a countable dense set of vectors $w$ in the open unit ball. Continuity and the supremum over that ball yield $p^0\ge|\mathbf p|$ almost everywhere. The cone is closed, so it contains the topological support of $\mu$ and of every $\rho_a$.

For a future timelike covector $c=(a,w)$ write $c\cdot_M p=a p^0-w\cdot\mathbf p$. We have just proved that the Laplace transform of $\mu$ there equals $C(\sqrt{a^2-|w|^2})$. It is therefore identical to the transform of $g_*\mu$ for every proper orthochronous Lorentz transformation $g$. To verify uniqueness, tilt both measures at any such $c$. They are finite. For any real four-covector $h$, the transforms evaluated at $c+z h$ are holomorphic on a strip $|\operatorname{Re}z|<\epsilon$ about the imaginary axis: choose $\epsilon>0$ so $c\pm2\epsilon h$ are future timelike. Their two finite Laplace integrals dominate the integrands and, on smaller strips, all derivatives. Equality for real $z$ in this interval extends to $z=i$. Varying $h$ identifies the Fourier transforms of the tilted finite measures. Fourier uniqueness and strict positivity of the tilt now imply $g_*\mu=\mu$. This gives exact finite-scale cone support and Lorentz invariance of the untilted two-point measure from radial OS data. Each $\rho_a$ retains its time-dependent exponential tilt.

**Schwartz tests for the unselected table.** Put $A=9/\pi^4$, and write $\mu_s=s^8\log^2(1/s)(p\mapsto sp)_*\mu$. The trace coefficient gives $0<s_0<1$ such that $t^8\log^2(1/t)C(t)\le A+1$ for $0<t<s_0$. Since $\mathbf 1_{\{q^0\le R\}}\le e\,e^{-q^0/R}$,
$$
\mu_s\{q^0\le R\}
\le e\,s^8\log^2(1/s)C(s/R)
\le e(A+1)R^8\frac{\log^2(1/s)}{\log^2(R/s)}
\le e(A+1)R^8,\qquad R\ge1,\quad 0<s<s_0.
$$
The Euclidean ball of radius $R$ is contained in this energy cap. For a Schwartz test $f$, choose an integer $N>8$ and put $M_N=\sup_q(1+\|q\|)^N|f(q)|$. Summing the shells $2^jR\le\|q\|<2^{j+1}R$ gives the uniform tail
$$
\int_{\|q\|\ge R}|f(q)|\,d\mu_s(q)
\le \frac{2^8 e(A+1)M_N}{1-2^{8-N}}R^{8-N}.
$$
The explicit limiting cone measure also has ball growth bounded by a constant times $R^8$, by homogeneity and local finiteness. Continuous compact cutoffs followed by $R\to\infty$ therefore extend the compact-test coefficient $3/(512\pi^5)$ to every Schwartz test of the unselected untilted chamber trace spectrum. The same estimate applies in the selected chamber. [Source comparison for the selected case][scaling]

**Finite Wilson Gram measurements.** For fixed $s>0$ and a fixed finite list of $(r,u)$, each normalized reading is a sesquilinear Gram entry between the original word and its heat/spatial translate. Four squared norms of their linear combinations recover the complex entry by polarization. Each norm uses its full linear combination on the positive half and the complex-conjugate reflected combination on the other half at the same actual finite seam. Positive time and fixed finite separations give the required stencil room once the mesh is fine enough. Reflected and unreflected raw lifts can differ. For $S$ the ordinary Wilson reading takes the mesh limit at fixed period and then the refined period limit. For the selected character use its prepared positive probability for the specified finite probes. Approximate the normalizing Gram entry $C(s)>0$ to relative accuracy before division. The ultraviolet limit follows after these fixed-$s$ readings or along a diagonal choosing each finite list and its accuracy separately. This recovers the continuum joint law through its transforms. The finite lattice inputs are positive Gram forms at their actual seam. [Finite prepared forms][forms] · [Seam, cutoffs and protected regions][prep]

I checked the spatial Fourier integral by exact symbolic simplification and inspected the frozen quotient, chamber, boost and normalization definitions. The sign, normalized density, factor $s$ in both momentum coordinates, and compact-test coefficient above agree with those definitions.
[chamber]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L57-L62
[joint]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Lift.lean#L60-L114
[plane]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Distribution/Tests.lean#L54-L58
[radial]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Verse/Day.lean#L18-L38
[motion]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Spec/Closed.lean#L33-L47
[adjoint]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Centered.lean#L64-L79
[coefficient]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/OctoberUnselectedTraceTransfer.lean#L96-L143
[physical]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/WilsonTrace.lean#L80-L117
[damp]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Duration.lean#L14-L53
[scaling]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/LogScaling.lean#L142-L166
[forms]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/OctoberProbabilityForms.lean
[prep]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c99027edd39227284a744e36524facffe67ffd1/n1/research/october_ym_majorana_20261124/october/compact_phase_preparation.md
