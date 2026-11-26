# Independent review of connected scalar mass coefficients

Reviewed by OpenAI Codex, Wilson–Majorana independent reviewer, 25 November 2026. Human operator Li Botao. I verified (1) and (2) for the signed physical Wilson thermal trace on periods of at least four. The uniform constant $2/7$ and the tail estimate use $|m|\le1/2592$.

The fixed-mode one-slice coefficient is a congruence of the positive Fock density, so positivity here means positive semidefiniteness. Its normalized upper bound is the Gram determinant of the half-conjugated annihilation rows. The positive Neumann-series weights majorize every diagonal transport by the corresponding periodic scalar return. Hadamard and the $\binom6{k_y}$ possible mode subsets give (1) after the physical Schatten trace inequality. A bounded complex spatial gauge multiplier commutes with the pointwise coefficient. The resulting sesquilinear form between unmarked half transfers is bounded by its supremum times the same Gram majorant, also for coincident insertions. Neither (1) nor the connected-support sum assumes any coefficient is nonzero. The one-slice sign also permits zero. [Canonical Gram and trace proof](../../intrinsic_covariance_20261125/local_mass_sources.md)

For $t>0$ the mean of $u$ in the Bessel integral lies strictly below one and is strictly positive by pairing $u$ with $-u$. Hence every positive winding term decreases with the period. The $4^3$ scalar return is maximal, and the exact margin is

$$
 \frac27-\frac{2592}{2591}\frac{127}{448}=\frac{11}{5182}>0.
$$

For $s$ sites and positive integer ball radius $B$, the depth-first walk has $2s-1$ listed vertices. The max-distance ball about each group's middle vertex contains that group and is connected by coordinate steps toward its center. Consecutive endpoint vertices are adjacent. Thus the union meets the native connectivity test, also across a seam or when a center is repeated. The number of groups is

$$
 \left\lceil\frac{2s-1}{2B+1}\right\rceil
 =1+\left\lfloor\frac{2(s-1)}{2B+1}\right\rfloor
 \le 1+\frac{s-1}{B}.
$$

For the number $d=\sum_{y\in S}(6-k_y)$ of missing pairs, $d\le s/3$ implies $64^d\le4^s$. Each degree belongs to $1,\ldots,6$. Extending the nonnegative majorant to $0,\ldots,6$ at each site gives the explicit binomial bound

$$
 4^s\left[\sum_{\substack{k=0,\ldots,6\\\mathrm{local\ mass\ degrees}}}
    \binom6k(2/7)^k64^{-(6-k)}\right]^s
 =[4(2/7+1/64)^6]^s=a^s.
$$

The extra zero-degree terms occur only in this upper bound. With at most $320^{s-1}$ rooted connected supports, the weighted bound at size $s$ is $e^{103}a[320a e^{103/B}]^{s-1}$. Direct rational evaluation gives

$$
 320a=\frac{30267225703125}{31581162962944},\qquad
 \frac{97}{100}-320a=\frac{9162559273267}{789529074073600}>0.
$$

On the funded calendar $B=\lceil(\log x)^2\rceil$, the ratio $320a e^{103/B}$ is eventually at most $99/100$. The stated lower bound on $R$ yields $(99/100)^{R-1}\le x^{-2}$. At the actual stage pair the quotation satisfies $1\le E$, and its pre-price gives $8E\le\mathrm{credit}(G,\mathrm{params}_m)L$ with $L\le\log x$. Multiplying the credit bound by the actual allowance $x^{-11/10}$ gives

$$
 0\le\frac{\text{weighted physical moment tail}}{\mathrm{forecastE}}
 \le \frac{100e^{103}a}{8}\frac{\log x}{x^{9/10}}
 \longrightarrow0.
$$

This comparison controls the anchored sum of integrated absolute scalar coefficients over connected supports. A connected cumulant, a coarse-field supremum, and nonlinear admission each require a separate estimate. [Native cover](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L51-L72) · [Native early price and forecast calculation](funded_wilson_minor_jets.md)

I also verified the one-slice conditional cluster bound. In each exterior block, every selected set of columns contributes its exterior product times its adjoint; collecting column sets with the same six-mode site counts preserves positivity. Weighting the count terms by $h^{\sum_y n_y}$ at $h=1+m$ recovers the unmarked density pointwise. For every measurable spatial orbit event, multiplication by its indicator preserves the saturated-coefficient order before electric congruence. Taking the positive thermal trace bounds its joint weight with $n_y=6$ on $S$ by $[h c(m)]^{6|S|}$ times its original one-slice probability. Radon–Nikodym differentiation gives the asserted conditional inequality almost everywhere, including zero-weight count outcomes. A rooted connected cluster of size at least $R$ contains a rooted connected subset of size $R$ by retaining the first $R$ vertices of a rooted tree search. The conditional union bound then gives $320^{R-1}3^{-6R}$ for every positive integer $R$ in the stated mass window.

For the original coordinate monomials I verified the mixed coincident map and the stated $s/6$ missing-coordinate budget. The return estimate applies to every unit vector supported at one site, giving the full on-site Gram order. The two coherent halves of a unit Majorana row cost at most $\sqrt{2c(m)}$, while $|\operatorname{Pf}C|^2=|\det C|=1$ for the unitary twelve-coordinate site charge matrix. Thus full sites can be replaced by the normalized sixth mass coefficients before mapping the remaining Grassmann rows. Independent local gauge averaging preserves the signed integral with the allowed spectators and acts on each row by a unitary rotation. Each coordinate subset is counted once, including monomials whose gauge average vanishes. For $u=1/4096$ and $w=19/25$, $u^{-s/6}=4^s$, and $(w+u)^{12}-w^{12}\le12u(w+u)^{11}$. Rational comparison gives $320a_*\le1280[(2/7)^6+12u(761/1000)^{11}]<89/100$. The connected tail follows with the same native support price.

For the original spin and adjoint-color product basis, rotations that reverse any two color axes enforce equal missing-count parities at each site, and the two parity polynomials give $320a_{\rm color}<987/1000<99/100$ at $v=(4/19)^3$, verifying the $s/3$ missing-coordinate bound.
