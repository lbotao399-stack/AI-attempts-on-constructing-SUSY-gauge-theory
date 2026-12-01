# A short-gap tolerance for sixteen compact-reference Ward endpoints

Issue 149, Wilson–Majorana B08.3. Li Botao and OpenAI Codex, input `0b84a51cded7633f96dae8437e5d6895cf2eefbd`. Write $X_\sigma(s)$ for the signed-vacuum-normalized electric, magnetic or full square in [the reflected-moment theorem](ward_reflected_moment_bounds.md). Let $X_{\sigma,0}(s)$ be the fixed-period limit of $X_\sigma(s)/g^2$ in the original compact Wilson–Majorana measure. The two bare endpoints are $m=\pm1/2592$. At each of the indicated lattice periods use both temporal spins and all three squares at every gap from 3 through the last input gap.

| Period $N$ | 51 | 54 | 57 | 60 | 63 | 66 | 69 | 72 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Last input gap | 15 | 16 | 16 | 18 | 18 | 20 | 20 | 20 |
| Physical gap $N/3$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |

If the original short-gap squares at an endpoint satisfy
$$
 \left|X_\sigma(s)/g^2-X_{\sigma,0}(s)\right|\le 2^{-32}X_{\sigma,0}(s),
$$
then at $t=N/3$, with $P$ the complete original numerator, $\widehat\delta$ the determinant and $Z_N$ the signed vacuum,
$$
 \operatorname{sgn}(m)\frac{P}{Z_N^2g^4}>\frac{2}{10^{17}},\qquad
 \frac{\widehat\delta}{Z_N^2g^4}>\frac{15}{10^{14}} .
$$
The reference inputs have zero discrepancy. Fixed-period convergence and strict positivity of these finitely many reference squares also imply the bounds for all sufficiently small positive couplings on this finite set. The coupling threshold obtained by convergence has no specified numerical value. The [whole-interval mass certificate](reflected_mass_cap.md) bounds the determinant through the interior and identifies the growing lags at which the unshifted comparison fails on the running family.

**Calculation.** In the notation of the [finite-period determinant, equations (4)–(13)][reference], the contribution of a nonzero spatial Fourier mode to the three squares in temporal spin $\sigma=\pm1$ is respectively
$$
 \frac p2 E(x-\sigma az),\qquad
 \frac p2 B(x+\sigma az),\qquad
 \frac p2\big[E(x-\sigma az)+B(x+\sigma az)+2Br y\big].
$$
Here $E,B$ are the two original clover strengths, $p$ the mode weight, $a$ the scalar pole factor, $r$ the ratio of the two hyperbolic sines, and $x,y,z$ the three thermal image products in equation (11) of that source. The mixed electric–magnetic term enters the full square with both contractions by the [split-spin traces][split]. At zero momentum put $b=1+m$. With $U$ and the scalar entry from equation (13), the electric and magnetic squares are $12(U-\sigma\,\mathrm{scalar})/N^4$ and $6(U+\sigma\,\mathrm{scalar})/N^4$; their sum is the full square. Thus all six planes and the compact harmonic term enter the short inputs.

The [certificate](check_reflected_compact_endpoints.py) sums every spatial mode with its sign-reflection and permutation multiplicities. It evaluates the short squares in 240-bit Arb arithmetic and rounds outwards to denominator $2^{180}$. It multiplies the two endpoints of each positive interval by $1-2^{-32}$ and $1+2^{-32}$ respectively, then applies the rational reflected-moment bounds and the original centered Ward identities. The physical cut and its neighbors are excluded from the input data. Across the eight periods in table order, rounding the lower signed numerator margins down in units $10^{-18}$ gives $(520,460,95,201,22,109,65,25)$ at negative mass and $(1328,848,320,294,80,136,80,35)$ at positive mass. As a separate check, all 32 direct numerator and determinant balls computed from the physical-gap Fourier rows of the pinned reference fall strictly within the unperturbed short-data intervals. Run `python3 -B check_reflected_compact_endpoints.py` with python-flint 0.9.0. [Independent review](ward_reflected_moment_bounds_review.md)

[reference]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md
[split]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/split_probe_roots.md
