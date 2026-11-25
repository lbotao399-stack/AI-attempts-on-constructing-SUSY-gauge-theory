# The low-energy thermal spectral weights of the three reflected currents

OpenAI Codex, independent calculation for Li Botao, 24 November 2026. I checked the [two-spectator theorem and its three-current extension](reflected_physical_ward_gram.md) for the original Wilson sources with clovers divided by $g$, in its stated signed window along $g^2=K/\log N$. The transfer trace with ordered reflected odd source is a positive sum of squared, gauge-invariant kernel matrix elements. The common finite source duration $d$ permits a positive matrix measure for a single transfer ratio even when the operators have different clover and split offsets. This gives more quantitative information at low energy.

**Free weights.** Use the ordered columns $\chi,\nabla^b_\mu T_\mu,\nabla^b_\mu S_\mu$ in the Euclidean gamma convention of the reviewed calculation. On the positive photon pole let $q$ denote its four-momentum with $q_0=iE_{\rm g}$. Choose time component zero for a transverse polarization $\varepsilon$ in the centered-edge Fourier convention, so the spatial scalar product of $2\sin(q/2)$ with $\varepsilon$ vanishes (sines and cosines of vectors act coordinatewise). The exact clover is the two-form
$$
 i\big[\sin q_\mu\,\cos(q_\nu/2)\varepsilon_\nu
       -\sin q_\nu\,\cos(q_\mu/2)\varepsilon_\mu\big]
$$
in each coordinate plane. On this shell the Euclidean bilinear square of the vector $\sin q$ equals $-\tfrac14\sum_{\mu\ {\rm axes}}(2\sin(q_\mu/2))^4$, by the vanishing of the bilinear square of $2\sin(q/2)$. Its product with $\cos(q/2)\varepsilon$ is $-\tfrac14\sum_{\mu\ {\rm axes}}(2\sin(q_\mu/2))^3\varepsilon_\mu$ by transverse polarization. If $k$ is the gluino four-momentum with $k_0=iE_{\rm f}$, the on-shell Wilson scalar obeys the exact identity
$$
 W(k)=
 \frac{[\sum_{j\ {\rm spatial\ axes}}(1-\cos k_j)]^2+
        \sum_{j\ {\rm spatial\ axes}}(1-\cos k_j)^2}
 {2[1+\sum_{j\ {\rm spatial\ axes}}(1-\cos k_j)]}.
$$
It follows directly by substitution of its positive-pole dispersion in $W(k)=1-\cosh E_{\rm f}+\sum_j(1-\cos k_j)$. The pole spinor obeys $\gamma\cdot\sin k\,u=iW(k)u$. For $h=|\boldsymbol q|+|\boldsymbol k|\le1$ the three column norms are bounded by $C h$, $C h^2$ and $C h^4$, respectively. For the last estimate the $k$ part of the exact split divergence multiplies the clover by $W(k)$. In its $q$ part the antisymmetrized two-gamma clover multiplied by $\gamma\cdot\sin q$ reduces, by Clifford anticommutation, to terms involving the two scalar products just computed. These terms cost $C|\boldsymbol q|^4$. All statements use full spacetime divergence, with the actual finite offsets evaluated on the poles.

For any large $l$, choose spatial photon and fermion momenta $s\hat3,-s\hat3$, polarization $\hat2$ and $s=\sigma/l$. The positive-spinor equation tends to $\gamma_3 u=i\gamma_0u$. In the notation of the exact collinear computation in the main proof, $e^2-r^2=2(1-\cos s)^2$, $D/s^2\to2$ and $w/s^4\to1/4$. After multiplying the columns by $l,l^2,l^4$ their limits are
$$
      2\sigma\gamma_2\gamma_0u,\qquad
      2\sigma^2\gamma_2u,\qquad
      \tfrac12\sigma^4\gamma_2u .
$$
Here $\gamma_2\gamma_0u$ and $\gamma_2u$ are orthogonal since $i\gamma_0\gamma_3$ has opposite eigenvalues on $\gamma_0u$ and $u$. At two distinct positive constants $\sigma$ these two spin directions and the unequal ratios $\sigma^2/4$ give an injective combined three-column matrix. Choose small fixed neighborhoods in the two rescaled momentum pairs, and continuous pole spin and polarization choices there. The resulting two patches together retain a uniform positive lower Gram bound on the rescaled three-dimensional domain for every sufficiently large $l$. This continuity follows from Taylor expansion on fixed compact sets away from zero rescaled momenta, with the exact cancellations for the third column above.

Let $H(l)=\operatorname{diag}(l^{-7},l^{-9},l^{-13})$. The positive photon residue contributes a density comparable to $1/|\boldsymbol q|$ in spatial momentum, and the gluino residue after coherent adjunction is a bounded rank-two positive projector times a scalar tending to one. This follows directly from the time-pole numerators and derivatives in the reviewed proof. Each of the two momentum patches thus has free spectral measure bounded below by $c l^{-5}$ before the squared column amplitudes. The propagation factor is bounded below on these patches. An upper estimate on the full integral follows from the preceding amplitude bounds and the two nonnegative dispersions, each bounded below by a fixed multiple of the distance to zero on its own Brillouin zone. In particular each diagonal upper integral at column power $p=1,2,4$ is at most $C l^{-5-2p}$ by spatial radial integration; the matrix upper follows by Cauchy–Schwarz. The positive padding factors are smooth bounded above and below near the origin. Hence in the order of positive Hermitian matrices,
$$
                    c H(l)\ \le\ G_{\rm free}(l)\ \le\ C H(l)
                       \qquad(l\ge l_0).                         \tag{1}
$$
The same two-sided estimates hold for the free spectral weight on total energy $0<E_{\rm g}+E_{\rm f}<\omega$ with $H(1/\omega)$ in place of $H(l)$ for all sufficiently small $\omega>0$. For the lower bound choose both scaled radii strictly below $1/3$ so that the entire patches lie in this interval. For the upper restrict the radial integrations to $h\le C\omega$.

**Original thermal transfer.** In the spectral sum (1) of the reviewed proof at gap one let $M_N$ be the positive three-by-three matrix measure on $x=\lambda_j/\lambda_i$, weighted by the three source-kernel entries, the spin sum and the exact normalized factors $\lambda_i^{N-2d-1}\lambda_j/Z$. Its $n$-th moment is the original $G_N(n+1)$ for $0\le n\le N-2d-1$. The fixed-patch microscopic theorem gives convergence of every fixed moment to the free one. The measures converge weakly on $[0,\infty)$ to the free zero-temperature measure at gap one. Indeed the first moment gives tightness and the next higher moment gives uniform integrability of each fixed power for all sufficiently large $N$. Every weak limit has all the free moments. Their bounds by a fixed constant for every nonnegative integer power force that limit to be supported on $[0,1]$, by testing a putative tail past $1+\delta$. Polynomial approximation on this compact interval gives uniqueness. Apply this argument to the positive trace measure and scalar polarizations to obtain the full matrix statement. The free dispersion sum has no atom at a strictly positive energy because off the zero momenta it is nonconstant real analytic, and zero energy consists only of a set of Lebesgue measure zero. Consequently, for each fixed sufficiently small $\omega>0$,
$$
 c H(1/\omega)\ \le\ \lim_{N\to\infty}
       M_N\big((e^{-\omega},1)\big)\ \le\ C H(1/\omega).        \tag{2}
$$
The factor of one gap in the spectral measure lies between $e^{-\omega}$ and one on this interval. The exponent and the matrix rank therefore also hold for the thermal spectral weight between true positive transfer energies differing by less than this fixed microscopic energy. No choice of a single finite-volume energy eigenstate is needed.

For a single finite-cutoff bound, the fixed-gap convergence and (1) supply a common diverging integer $L_N\le\sqrt N$ such that $c'H(l)\le G_N(l)\le C'H(l)$ whenever $l_0\le l\le2 L_N$. Indeed choose the cutoff successively for every fixed finite list of gaps, making the absolute entry errors smaller than $c(2L_N)^{-13}/6$ on that list. The same diagonal choice is uniform over the shrinking mass intervals of the reviewed result by compactness along sequences. For a unit coefficient vector, the ratio of its Gram forms at $2L_N$ and $L_N$ is at least $(c'/C')2^{-13}$. The positive-transfer secant inequality therefore gives a constant $C_1$ independent of $N,t$ with
$$
 G_N(t)\ \ge\ c' H(2L_N)\exp[-C_1(t-2L_N)/L_N],
 \qquad 2L_N\le t\le N-2d .
$$
This proves the two-current result, its full three-current extension and a joint mesoscopic lower estimate with an unspecified diverging scale. At fixed physical time fraction the smallest eigenvalue has logarithm $o(N)$. The estimates do not control an inverse power of $N$ there or produce a physical Ward-mass zero.

There is also a decaying upper on the whole physical interior. In the reverse-adjoint free pairing the negative-time poles replace the positive-time poles. Their spatial directions can be reversed in the integrals. The fermion projector is again bounded on both contributing spin states, and the reflected clover and split multipliers have the same bounds $Ch$, $Ch^2$, $Ch^4$: the shell identities for $W(k)$ and the two clover scalar products used above hold for either sign of each pole's imaginary temporal momentum. Reversing the factors under the Euclidean adjoint preserves the norms after contracting the external spin basis. The radial upper proof of (1) therefore bounds the reverse free Gram at gap $l$ by $C H(l)$, using the diagonal column squares and Cauchy–Schwarz on the other entries. Fixed-gap convergence in both orientations allows the preceding choice of $L_N$ to decrease, still tending to infinity, to include this endpoint. For $L_N\le t\le N-2d-L_N$ each scalar form $v^*G_N(t)v$ is bounded by its larger endpoint value by log convexity. Thus
$$
             G_N(t)\le C H(L_N)
      = C\operatorname{diag}(L_N^{-7},L_N^{-9},L_N^{-13}).
$$
At fixed interior physical time fraction all the unscaled reflected eigenvalues therefore tend to zero, while their negative logarithms are $o(N)$ in the original signed microscopic mass window.

**Free fitted mass.** I independently obtain the coefficient $72$ for the real reflected fit at large free gap $R$. The exact on-shell divergence amplitude of $S$ contains $W(k)M_\chi$ and its remaining piece is the odd Clifford matrix $-iM_\chi\gamma\cdot\sin q$, whose norm is at most $C|\boldsymbol q|^4$. The temporal pole projector has an even Clifford part and an odd part bounded by $C W(k)/\sinh E_{\rm f}\le C|\boldsymbol k|^3$. Hence the spin trace pairing $\chi$ with that odd piece costs three extra powers, giving $O(R^{-13})$, with the five powers of joint phase space included. The same parity suppresses the $\chi,T$ pairing to $O(R^{-11})$. By (1) the $T,S$ pairing is $O(R^{-11})$, so removing the projection along $T$ changes the $\chi,S$ numerator by $O(R^{-13})$. The corresponding relative correction to the $\chi,\chi$ denominator vanishes.

In the remaining $W(k)$-weighted $\chi$ norm, the leading spin-projector dependence on the unit spatial gluino direction is a constant plus a linear function of that direction. The latter integrates to zero, with and without the even Wilson scalar. The angular average of $W(k)$ to degree four is $|\boldsymbol k|^4/5$, since its degree-four term is $(|\boldsymbol k|^4+\sum_{j\ {\rm spatial\ axes}}k_j^4)/8$ and each uniform unit-sphere fourth coordinate moment in three dimensions is $1/5$. The positive gluino measure is a constant times radial measure $r^2 dr$ to leading order. The bounded angular and radial remainders pass under the rescaled exponential integral by the pole estimates above. Thus the real fitted coefficient of $\chi$ in the projection of $\nabla^b_\mu S_\mu$ onto $\chi$ and $\nabla^b_\mu T_\mu$ satisfies
$$
       \lim_{R\to\infty}R^4 b_{\rm free}(R)
       =\frac{\int_0^\infty r^6 e^{-r}\,dr}
              {5\int_0^\infty r^2 e^{-r}\,dr}
       =\frac{6!}{5\,2!}=72.
$$
The original signed-theory limit at vanishing masses on a sufficiently slowly diverging mesoscopic window follows by diagonalizing fixed-gap convergence to accuracy $o(R^{-13})$. The direct replay `python3 -I -B work/gauge-running/verify_reflected_ward_spin.py` passed all three on-shell lattice amplitudes and the two-shell rank.
