# A sparse set of rough faces in the signed lower-mass Ward test

Wilson–Majorana B08.3.3, [Issue 15][issue]. Li Botao with OpenAI Codex. Use $N=3t\ge36$, $V=N^4$, $\beta=4\log N$, periodic spatial gluinos and the antiperiodic temporal seam. At $m=-\delta$, $0<\delta<1$, let $P$ be the determinant of the two integrated full mixing-current and supercurrent columns at $t=N/3$, divided by the physical signed partition squared when the columns are in raw units. Its two histories are independent.

For $-1\le c<1$, count in each of the six orientations the faces whose fundamental half-trace is at most $c$. Form $P_{<k}$ by restricting each history to counts below $k$ and retaining the original signed-vacuum units. For any fixed $A,L>0$, take $\delta=A/\beta$, $k=\lceil LV/\beta^2\rceil$. Then
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac{\beta}{V}
 \log|P-P_{<k}|\le24 A G-L(1-c),\qquad
 G=\int_{[-\pi,\pi]^3}\frac{d^3p}{(2\pi)^3}
 \frac1{4-\cos p_1-\cos p_2-\cos p_3}\le\frac{1025}{3584}.            \tag{1}
$$
Use $\log0=-\infty$. The bound applies to the mass range required by the [separated odd-state test][strategy], including $A\ge77/100$. Taking $L>24AG/(1-c)$ gives an exponentially small absolute error in $V/\beta$ in the original numerator. It leaves the sign of the retained integral to be determined.

## Positive mass comparison with the free spatial resolvent

The [singular-value comparison][floor] gives $F_j(-\delta)\le\delta^{-j}p_{+\delta}$, where $F_j$ bounds every undivided complementary $2j$-row cofactor on orthonormal rows and $p_{+\delta}$ is the positive oriented Pfaffian. To price the change of thermal partition, use the [canonical Fock density][mass]. Let $B_0=4-H$ be the spatial slice matrix, with $H$ equal to half the sum of the three spatial adjoint shifts and their adjoints. There are $6N^3$ one-particle modes and $B_0\ge I$. Before the mass-independent congruence, the density ratio on an occupation vector is the product of $(b_i+\delta)/(b_i-\delta)$ over unoccupied eigenvalues $b_i$ of $B_0$. The largest ratio uses every mode. Since $0<\delta<1$ and $b_i\ge1$,
$$
 \log[(b_i+\delta)/(b_i-\delta)]
 =2\operatorname{atanh}(\delta/b_i)
 \le b_i^{-1}\log[(1+\delta)/(1-\delta)] .
$$
The independent internal reviewer supplied the spatial comparison. Expand $(4-H)^{-1}$ in its convergent geometric series since $\|H\|\le3$. Every closed walk in $\operatorname{Tr} H^s$ carries its original positive hopping weight and the trace of its unitary holonomy. Its real part is at most the dimension of the site fiber, attained at the identity field. Thus $\operatorname{Tr} B_0^{-1}\le6N^3 G_N$, where $G_N$ is the normalized average of the integrand $1/(4-\cos p_1-\cos p_2-\cos p_3)$ at the $N^3$ periodic spatial momenta $p_i=2\pi n_i/N$. The complete Fock density inherits the resulting order bound after the congruence. The physical transfer written $K^{1/2}vF_m^{\rm can}K^{1/2}$ preserves this order. Compare positive eigenvalues and take the trace of their $N$th powers to obtain
$$
 0< Z_{+\delta}/Z_{-\delta}
 \le [(1+\delta)/(1-\delta)]^{6VG_N}.                                \tag{2}
$$
This procedure estimates both partitions in their original normalization, and the right side contains the full fermion volume cost.

The Riemann sums converge to $G$. In the momentum integral, and on the even-period grid at $N=36$, the sum $H(p)=\cos p_1+\cos p_2+\cos p_3$ has symmetric distribution. Its second and fourth moments are $3/2$ and $45/8$ by independence and the one-axis moments $1/2,3/8$. Since $|H(p)|\le3$, expand $4/(16-H(p)^2)$ through the quadratic term and bound the remaining geometric factor by $16/7$. This gives $G,G_{36}\le 1/4+3/128+(45/8192)(16/7)=1025/3584$.

## The six orientations in the physical signed units

For any positive $\delta$, every singular value of $D_W(+\delta)$ is in $[\delta,8+\delta]$. The lower bound is accretivity. For the upper bound each forward/backward gamma-projected pair of shifts is unitary, since the spin projections are orthogonal and complementary. Add the four diagonal terms and the mass. To use a different axis as time, first compare the two positive-mass Pfaffians at the same gauge field with their antiperiodic seams on the two respective axes. Put $n=\lfloor(N-1)/2\rfloor$ and $r=4/(4+\delta)$. Parameterize the squared interval by $x=(4+\delta)^2(1+2r\cos\theta+r^2)$. The two logarithm series for $1+r e^{\pm i\theta}$ give a degree-$n$ polynomial in $x$ approximating $\log x$ with uniform error at most $2r^{n+1}/[(n+1)(1-r)]$. Trace powers of $D_W^\dagger D_W$ through degree $n$ agree at the two seams because walks with at most $2n<N$ hops cannot wind. Since $\log p_{+\delta}$ equals one fourth of the trace of the logarithm in dimension $12V$, the Pfaffian ratio is at most $e^{R_N}$, where
$$
 R_N=\frac{12V r^{n+1}}{(n+1)(1-r)}.
$$
The rotated unconditioned partition equals the original $Z_{+\delta}$ by coordinate and spin-frame symmetry. For a family of temporal faces the comparison uses the original seam, with zero seam cost.

In one orientation choose $k$ faces and reduce their Wilson couplings by a factor $0<\lambda<1$. They share an axis. Under $p_{+\delta}$ positivity and the [thermal transfer tilt][transfer] bound the probability all have $q_f\le c$ by $e^{R_N}[\lambda^{-3/2}e^{-(1-c)(1-\lambda)\beta}]^k$. A union over orientations and subsets bounds the integral of $F_j(-\delta)$ on the removed region divided by $Z_{-\delta}$ by
$$
 6\delta^{-j}\left(\frac{1+\delta}{1-\delta}\right)^{6VG_N}
 e^{R_N}\binom Vk[\lambda^{-3/2}e^{-(1-c)(1-\lambda)\beta}]^k.        \tag{3}
$$
For the unrestricted cofactor only $\delta^{-j}$ times the partition ratio in (2) is required. For $\delta=A/\beta$, the mass-ratio bound has logarithmic rate $12AG$ in units $V/\beta$. The seam cost in these units tends to zero, as do the factors from $\binom Vk\le(eV/k)^k$ and the fixed $\lambda$ cost per face. Taking $N\to\infty$ before $\lambda\downarrow0$ therefore gives a one-history rate $12AG-L(1-c)$.

Pointwise each full marked component is bounded by $2304N^3 F_1$. Each [clover matrix][ward] has operator norm at most one, hence color-coordinate norm at most two in the $-i\sigma_i/2$ basis. A spin row sums at most six planes with unitary Clifford factors, giving norm at most twelve for the probe and the sink. The projection trace has sixteen unit-bounded coefficients, and the centered-difference weights have absolute sum one. The spatial sum has $N^3$ sites. The removed part of the two-history determinant is thus bounded by $4(2304N^3)^2$ times the single-history removed and unrestricted $F_1$ integrals, each in units of $Z_{-\delta}$. The second history costs a second mass ratio. This proves (1). For fixed $0<\delta<1$ and $k=\lceil LV/\beta\rceil$, the same proof gives the logarithmic upper rate $12G\log[(1+\delta)/(1-\delta)]-L(1-c)$ in units $V$.

There is a sharper bound on the change of the signed determinant when $e=12AG-L(1-c)<0$. In that case the left side of (1) is at most $e$. Indeed $m=-A/\beta$ lies in the bare cap for all sufficiently large $N$. In the [physical separated current estimate, Eq. (1)][current], the loss $h$ is bounded by $N^{-1}\log(Z_{\rm abs}/Z_m)$. Equation (2) above and $|p_{-\delta}|\le p_{+\delta}$ give $h\le6N^3G_N\log[(1+\delta)/(1-\delta)]$. Thus the *signed* unrestricted current components are polynomially bounded after the spatial sum and spin projections. The shifted times $t\pm1$ obey the required separation. The mixing and supercurrent consist of the same bounded electric and magnetic components. If $M_1,M_2$ are the two full integrated columns, let $B_1,B_2$ denote their removed parts in the original units. Bilinearity gives
$$
 P-P_{<k}=\det(B_1,M_2)+\det(M_1,B_2)-\det(B_1,B_2).
$$
The first two terms have rate at most $e$ by (3); the last has rate at most $2e$. This preserves the negative-mass signed cancellations in the unrestricted factor. For fixed negative mass inside the original cap the same improvement replaces $12G$ by $6G$ in the fixed-mass upper rate when that one-history rate is negative.

## Explicit tests at period 36

Count nonpositive faces among all $3V$ temporal plaquettes together and write $P_{\mathrm{time},<k}$ for the determinant with this restriction on each history, still in the same signed-vacuum units. At $N=36$,
$$
 \begin{aligned}
 |P-P_{\mathrm{time},<5184}|&<2^{-2500} &&(m=-1/2592),\\
 |P-P_{\mathrm{time},<V}|&<2^{-6000000} &&(m=-1/2).
 \end{aligned}                                                       \tag{4}
$$
There is a single family with subset count $\binom{3V}{k}$. Take $\lambda=1/8$ so its per-face price is $16\sqrt2/(6\cdot36^3)<1/12000$. Since $e<3$, the error is bounded by
$$
 4(2304N^3)^2\delta^{-2}
 \left(\frac{1+\delta}{1-\delta}\right)^{12VG_{36}}
 \left(\frac{9V}{12000 k}\right)^k .
$$
At the narrower mass $(2593/2591)^{1296}<11/4$ and $6V=1296\cdot7776$, with $7776G_{36}<2224$. At $\delta=1/2$, $12G_{36}<7/2$. The [integer checks][check] give both margins. As a further application to the earlier [temporal sheet test][floor], the condition that each parallel temporal two-torus has a nonpositive face already gives a bound below $2^{-849}$ for $j=0,1$ in signed units at $m=-1/2592$. Indeed the positive-mass probability is at most $3\cdot9^{-1296}$ by the same temporal face union, and the cofactor conversion costs at most $2592(11/4)^{2224}$.

Both signs occur on the [equal-action smooth profiles][bulk] in the retained region. Equation (4) sets an absolute precision sufficient to transfer a sign from the retained integral if its corresponding strict margin is obtained. Its value and the full all-period lower-side sign are open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[floor]: clover_trace_floor.md
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[ward]: ../stage30_20261124/wilson/ward/current_and_ward.md
[bulk]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_matched_flux_orbits.md
[strategy]: ../../../docs/november-research-choice.md
[check]: verify_negative_mass_bulk.py

[current]: ../wilson_physical_flux_current/README.md
