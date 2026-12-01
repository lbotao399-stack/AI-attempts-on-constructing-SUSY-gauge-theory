# The covariant spatial spectrum of the complete magnetic gluino-glue row

Li Botao, human operator. OpenAI Codex, calculation for [Issue 107][issue] on Wilson–Majorana input [bbb3c7bd][input]. Take the original temporal-antiperiodic theory at $3\mid N$, $N\ge36$, $\beta=4\log N$ and $|m|\le1/2592$. The November chiral [reflected-form proof][chiral] uses positivity to control mixed source readings. Here the physical reflection and charge adjoints are those of the [original signed transfer][paired]. The November massive-QCD [local Wilson hop expansion][qcd] supplies the stencil comparison. The spatial shifts in the following calculation carry the actual adjoint links.

Let $B_m$ be the positive spatial Wilson occupation matrix. Its mass-independent part $B_m-(1+m)I$ is the positive covariant half-Laplacian on the periodic spatial slice, with spectrum in $[0,6]$. In the original source, $F_{ij}$ is the three-color vector of four-leaf spatial clovers on that whole slice. For a Borel interval $I\subset[0,6]$, project each such vector with $\mathbf1_I(B_m-(1+m)I)$ before forming the spatial sum of the magnetic gluino-glue row. The original [four-spinor CAR identity, (21)–(23)][car] is quadratic in arbitrary real coefficient vectors for the three blades. The projector is real, gauge covariant, spin independent and commutes with $B_m^{-1/2}$. Thus for either coherent order the complete Hilbert square is the following positive multiplication operator times the Fock identity, in units $\beta/N^3$:
$$
 \frac{2\beta}{N^3}\sum_{1\le i<j\le3\;\mathrm{spatial\ planes}}
 \langle F_{ij},\mathbf1_I(B_m-(1+m)I)B_m^{-1}F_{ij}\rangle .
 \tag{1}
$$
The inner product is the supplied real spatial and color inner product. For $I=[0,6]$ this is exactly the original spatially summed source with all off-diagonal entries. The four-spinor factor two includes both independent Majorana modes. The two operator orders each have this value.

## Limit on the signed thermal slice

Write $y_\mu=1-\cos k_\mu$ at Brillouin momentum $k$, $W_s=y_1+y_2+y_3$, and $W=W_s+y_0$. In every fixed $L^p$, $1\le p<\infty$, of the original positive thermal slice marginal, (1) differs by $o(1)$ from
$$
 6\sum_{1\le i<j\le3\;\mathrm{spatial\ planes}}
 \int_{[-\pi,\pi]^3}\!
 \frac{(1+\cos k_i)(1+\cos k_j)(y_i+y_j)\mathbf1_I(W_s)}
      {(1+m+W_s)\sqrt{W_s(W_s+2)}}\frac{d^3k}{(2\pi)^3}.
 \tag{2}
$$
Convergence is uniform on the bare-mass cap and in interval endpoints. A common spatial momentum for the complete source permits every relative momentum inside (2).

To prove the limit, start with a fixed polynomial of the covariant half-Laplacian in place of the complete multiplier in (1). Every term is a weighted path of fixed length from one clover to a second on the same slice. The adjoint link string transports both into the frame of the first root. At fixed displacement the [joint slice law][slice] gives the three independent colors of the Maxwell exact-curl projection. It applies to both complete clovers with the indicated fixed paths. Truncate the scaled two-clover product first. Its absolute value is bounded by a fixed sum of one-face $\beta(1-\operatorname{tr}U_P/2)$, uniformly integrable by the same law. For bounded truncations, joint convergence on each fixed translated block followed by spatial averaging gives convergence in mean square to the Maxwell mean: the Gaussian plane correlations at large relative separation tend to zero by their bounded Fourier multiplier. Tiling the torus by fixed blocks and then increasing their size uses only translation invariance and the triangle inequality. The one-face bound removes the truncation in $L^1$. Every fixed higher moment of the spatially averaged absolute path test is bounded by the [slab defect estimates][slab], so interpolation gives every fixed $L^p$. These statements apply along any convergent mass subsequence in the cap.

For the four equal-oriented leaves, the absolute square of the lower-corner Fourier multiplier is $(2+2\cos k_i)(2+2\cos k_j)$. In the source color convention each component of $F_{ij}$ has half the sum of the four rooted quaternion components. The one-color diagonal curl covariance is $(y_i+y_j)/W$. The factor two in (1), three colors, and the squared one-half thus give $3/2$ per plane with this Fourier multiplier. Translated paths give the corresponding Fourier phases; the flat half-Laplacian contributes $W_s$. Finally the normalized temporal integral of $(W_s+1-\cos k_0)^{-1}$ is $[W_s(W_s+2)]^{-1/2}$ for $W_s>0$. This proves (2) for polynomial tests, with the reciprocal and indicator replaced by that polynomial.

Uniform polynomial approximation now allows every continuous multiplier with error bounded by its uniform error times $2\beta N^{-3}\sum_{i<j}\|F_{ij}\|^2$. This last scalar is bounded in every fixed thermal $L^p$ and converges to $3C_4/2$ by the [unweighted clover law][clover]. In particular the Neumann expansion of $B_m^{-1}$ has operator-norm tail at most $[3/(4+m)]^{l+1}/(1+m)$ after path length $l$. For a cap sequence with $m\to m_*$ the reciprocal multiplier changes in uniform norm by at most $|m-m_*|/(1-1/2592)^2$. Each level set of $W_s$ has zero three-dimensional Lebesgue measure: fixing $k_1,k_2$ gives at most two values for $k_3$ on the circle. The integrand is integrable at $W_s=0$. Squeeze each interval with continuous majorants and minorants and use positivity to obtain the indicated $L^p$ limit. Partition $[0,6]$ into finitely many intervals of limiting mass at most $\epsilon$ and use monotonicity of the finite and limiting cumulative functions between partition points. This gives $L^p$ convergence of the supremum of their cumulative difference, hence uniformity also for moving intervals and either endpoint convention. The result holds in the spatial transfer frame. In an outer guarded history use its [spatial insertion bound][guard] with this $L^p$ error, retaining the same polar change of frame and the original clocks.

## Relative spatial momenta near the two edges

For $I=[0,a]$, the expression (2) as $a\downarrow0$ is
$$
 \frac{12}{\pi^2(1+m)}a^2+O(a^3).
 \tag{3}
$$
At $k=0$, put $r=|k|$. Then $W_s=r^2/2+O(r^4)$, the numerator summed over planes including its factor six is $48W_s+O(W_s^2)$, and the integrand equals $24r/(1+m)+O(r^3)$. Along each ray the radial limit is $\sqrt{2a}(1+O(a))$. Integration in $r^2dr/(2\pi^2)$ gives (3). For $I=[6-a,6]$ use the torus chart $k=(\pi,\pi,\pi)+v$ and $r=|v|$. Now $6-W_s=r^2/2+O(r^4)$, and the leading integrand is $\sqrt3\sum_{i<j}v_i^2v_j^2/[2(7+m)]$. Its angular mean uses $\int v_i^2v_j^2\,d\Omega/(4\pi)=r^4/15$ for distinct axes. Consequently (2) there equals
$$
 \frac{2\sqrt6}{35\pi^2(7+m)}a^{7/2}+O(a^{9/2}).
 \tag{4}
$$
All remainders are uniform on the cap, as the smooth denominators in the two charts stay bounded away from zero after the single low-edge radial factor has been extracted. These are iterated limits for the leading edge coefficients. The absolute convergence above is uniform in the window, with no claimed cutoff rate for resolving its leading power.

## Rational bounds for the complete row and the centered derivative

For the full interval denote (2) by $L(m)$. Its integrand is positive on a set of positive measure and is strictly decreasing in $m$ there. The [exact replay][check] gives
$$
\begin{array}{c|cc}
m&10^5 L(m)\ \text{lower}&10^5 L(m)\ \text{upper}\\ \hline
-1/2592&223715&223731\\
0&223679&223695\\
1/2592&223643&223659
\end{array}
$$
For the enclosure set $t_\mu=2\cos k_\mu$, $S=t_1+t_2+t_3$ and $T=S+t_0$. By spatial permutation the integral is nine times the four-torus mean of
$$
 \frac{(2+t_1)(2+t_2)(4-t_1-t_2)}{(8-T)(8+2m-S)} .
$$
Replace the two reciprocals by their geometric sums of even lengths 640 and 58. For each point the result is the exact nonnegative integrand times $(1-(T/8)^{640})(1-(S/(8+2m))^{58})$. The original four-dimensional integrand including the factor nine is at most $72/(1+m)$, since $(y_1+y_2)/W\le1$. Thus the missing integral is at most $72[\int(T/8)^{640}+(3/(4+m))^{58}]/(1+m)$ in probability torus measure. Each one-axis moment of $(2\cos k)^n$ is zero for odd $n$ and $\binom{n}{n/2}$ for even $n$. To evaluate the clover polynomial efficiently, the moment of $(t_1+t_2)^n$ is the square of this moment by the torus change $(k_1,k_2)=(u+v,u-v)$, which preserves normalized Haar measure. The joint moment with $t_1t_2$ is $4n/(n+2)$ times this two-axis moment, since $t_1t_2=2(\cos 2u+\cos 2v)$. The replay checks the resulting clover recursion against direct three-axis expansion through degree nine.

At the original Ward separation $t=N/3$ the [two-orientation magnetic derivative formula, (4)–(6)][paired], and its scalar envelope $31/(60t)$ give
$$
 \limsup_{N\to\infty}\ \sup_{|m|\le1/2592}
 \left[t\beta\bigl(-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr)
                       -\frac{31}{120}L(m)\right]\le0 .
 \tag{5}
$$
The physical derivative excludes equal transfer eigenvalues because their exact centered response is zero. Their positive square remains in (1). The two-arc envelope gives an upper bound only. The [mixed-row calculation](magnetic_filtered_ward.md) controls the signed interference as a measure in this spatial spectrum. Its total sign at the lower mass endpoint remains open.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbb3c7bdb18ba339c4c68447cff77f5bf2350eb0
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L35-L70
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/PCAC/Bare.lean#L43-L61
[paired]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_magnetic_thermal_envelope_20261201/complete_paired_magnetic_bound.md
[car]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/conditional/complete_spatial_thermal_magnetic_bound.md
[slice]: endpoint_maxwell_ward.md
[slab]: electric_slab_moments.md
[clover]: four_leaf_electric_clover.md
[guard]: physical_current_root_contact.md
[check]: check_magnetic_row_resolvent.py
