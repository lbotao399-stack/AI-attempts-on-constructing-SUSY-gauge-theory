# An admissible Ward zero from short-gap bounds throughout the mass interval

Issue 149, Wilson–Majorana B08.3, Li Botao and OpenAI Codex, input `e54e699fbaa8944ffab0e5716b476cc7e3adaa63`. Use the eight periods and the six divided short squares in the [endpoint certificate](reflected_compact_endpoint_certificate.md). Suppose its relative input tolerance $2^{-32}$ holds at every mass $|m|\le1/2592$, on one original physical ensemble family continuous in mass with positive signed vacuum $Z_N$. Then the original fitting determinant obeys
$$
 \inf_{|m|\le1/2592}\frac{\widehat\delta}{Z_N^2g^4}>\frac{14}{10^{14}}
$$
at each of these periods. The endpoint signs therefore bracket an interior zero of the physical numerator $P$ with $P/\widehat\delta=0$. No uniqueness assumption enters.

**Uniform interval calculation.** For each of the even and odd interpolation rules in the [reflected-moment proof](ward_reflected_moment_bounds.md), let $c$ denote a coefficient of an original or reflected short square. The lower bound on the target square divided by $g^2$ has coefficient $c-2^{-32}|c|$ on the corresponding reference square. The upper bound has coefficient $c+2^{-32}|c|$. The reference squares are positive throughout the cap. In the nonzero modes the [original traces](reflected_compact_endpoint_certificate.md) have $x\ge |z|$, $|a|\le1$, and $Br y\ge0$ at these short gaps. The separate compact harmonic term in each square is strictly positive since both powers of $1+m$ are positive.

Each bounding linear combination is real analytic on the mass interval. The nonzero Fourier modes have strictly positive fermion and boson energies on the cap. The zero mode uses only integer powers of $1+m$ and its positive denominator. For each linear combination $f$, the verifier bounds
$$
 f(m)\in f(0)+m f'(0)+\frac{m^2}{2} f''(0)+\frac{m^3}{6} f'''(0)
       +\frac{m^4}{24}\,f^{(4)}([-1/2592,1/2592]).
$$
The last set denotes the range of the fourth derivative on the cap, enclosed by interval arithmetic. The four center coefficients are computed before multiplying by the interval mass. For the last coefficient the constant input to the Taylor series is the entire mass cap and the linear input is one. The arithmetic operations, square roots and inverse factors preserve inclusion of the derivative divided by $4!$ for every real center in this cap.

Eight equal closed panels cover the mass interval. On each panel, evaluating the preceding polynomials with outward rounding encloses the three spin squares at $N/3$ and its two neighbors. Substitution in the original centered determinant, with opposite spins on the two histories, gives the stated bound. The [full-cap calculation](check_reflected_mass_cap.py) runs with python-flint 0.9.0 at 200-bit precision. The certified lower bounds rounded down in units $10^{-15}$ are $3418,2034,1241,781,498,329,218,145$ in order of increasing period. [Independent AI review](ward_reflected_moment_bounds_review.md)

For these finitely many regulators, the fixed-period compact convergence is uniform in mass for the finitely many separated clover insertions. The positive minima of their reference squares on the cap therefore give a common sufficiently small coupling on which the short-input test holds. A sufficiently small single $K_0>0$ likewise works on this finite set at $g_N^2=K_0/\log N$. The calculation supplies neither a numerical value of $K_0$ nor estimates for its unbounded cutoff tail. [Fixed-period compact residue](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/sources/compact_ward_root.md)

**Where the short-gap comparison fails on the running tail.** Fix $m=1/2592$, put $M=\log(1+m)$ and let $p_\sigma$ be the full square in either spin. Write $p_{\sigma,0}$ for its divided compact reference at the same period. On $g^2=4/\beta=K_0/\log N$ with one fixed $K_0>0$, for integer $s\to\infty$, $s\le N/2$,
$$
 0\le\frac{p_\sigma(s)}{g^2p_{\sigma,0}(s)}
    \le C_m s^4\alpha_N^s,\qquad
 -\beta\log\alpha_N\longrightarrow\frac{1}{4(1+m)} .
$$
Indeed the [original spatial-sheet estimate, equation (4)][sheet] bounds $p_\sigma(s)/g^2$ by $2C_m e^{-Ms}\alpha_N^s$ on this interval. For a lower bound on the compact reference, use $x\ge|z|$, $|a|\le1$, $E\ge B$ and $y\ge0$ in its [full-square formula](reflected_compact_endpoint_certificate.md). The contribution at each nonzero mode is at least $p B x$ in that formula's notation. Keep only spatial Fourier indices with each of their three coordinates in $[\lceil N/s\rceil,2\lceil N/s\rceil)$. Eventually these are distinct points of the original grid, and there are at least $(N/s)^3$ of them. For their three-momenta $\boldsymbol k$, $2\pi/s\le |\boldsymbol k|\le6\pi\sqrt3/s$. Equation (7) of the finite-period determinant gives $B\ge c|\boldsymbol k|^2$ near zero. The dispersion relations (4) give $\omega_b\le|\boldsymbol k|$, $\sinh\omega_b\le C|\boldsymbol k|$, and $\omega_f\le M+C_m|\boldsymbol k|^2$. For the last inequality the fermion hyperbolic cosine is smooth with vanishing first derivative at zero and $\sinh M>0$. The forward image alone in $p x$ is bounded below by $c_m e^{-s(\omega_b+\omega_f)}/(N^3\sinh\omega_b)$, since $1-e^{-N\omega_b}\le1$, $1+e^{-N\omega_f}\le2$ and $1+m+w$ is bounded. Summation gives $p_{\sigma,0}(s)\ge c_m s^{-4}e^{-Ms}$ uniformly, proving the ratio bound.

In particular the ratio tends to zero whenever
$$
 \liminf_{N\to\infty}\frac{s}{\beta\log s}>16(1+m).
$$
For any constant $A>16(1+m)$ this already holds at $s=\lceil A\beta\log\beta\rceil$. The relative tolerance from the eight-period certificate therefore fails at the positive endpoint if an extension includes these gaps.

A multiplicative comparison normalized at gap three has a necessary energy correction. Suppose the actual full square divided by its value at three is within fixed positive upper and lower factors of $e^{-\Delta_N(s-3)}p_{\sigma,0}(s)/p_{\sigma,0}(3)$ at a gap with $s/(\beta\log s)\to\infty$. At gap three, $p_\sigma(3)/g^2$ has a strictly positive fixed-gap limit by the [massive physical comparison][fixed]. The compact reference $p_{\sigma,0}(3)$ is uniformly bounded: its zero mode costs $C_m/N^4$, and for nonzero modes $N\omega_b$ is bounded below away from zero, $\sinh\omega_f\ge\sinh M$, and the electric and magnetic strengths vanish quadratically at zero. Substituting the ratio bound and taking logarithms gives
$$
 \liminf_{N\to\infty}\beta\Delta_N\ge\frac{1}{4(1+m)} .
$$
At $s=\lceil A\beta\log\beta\rceil$ the same division instead gives the lower bound $1/[4(1+m)]-4/A$. This shift also has a direct test on the original ensemble. The sum from $j=3$ through $s-1$ of
$$
 \log\frac{p_{\sigma,0}(j+1)p_\sigma(j)}
               {p_{\sigma,0}(j)p_\sigma(j+1)}
$$
equals the logarithm of the reference-to-physical ratio at $s$ minus its value at three (the common factor $g^2$ cancels). All the squares are strictly positive by the positive transfer measure with nonzero mass at gap three. Bounding the maximum by the arithmetic mean from below gives
$$
 \liminf_{N\to\infty}\ \beta\max_{3\le j<s}
 \log\frac{p_{\sigma,0}(j+1)p_\sigma(j)}
               {p_{\sigma,0}(j)p_\sigma(j+1)}
 \ge \frac{1}{4(1+m)}-\frac4A .
$$
For $A>16(1+m)$ this is a strictly positive departure of a neighboring-gap ratio in each spin on the actual running ensemble. The relative electric–magnetic ordering remains open.

[sheet]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_endpoint_slice_shift.md
[fixed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
