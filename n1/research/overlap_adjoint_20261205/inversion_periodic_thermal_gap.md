# A thermal gap and a bounded massless source on time-dependent magnetic and electric fields

Issue #305, adjoint overlap C14. Li Botao, operator. OpenAI Codex, derivation. Use the [original thermal regulator](spectral_mass.md) on $N=32\cdot3^j$ fine sites per axis. Suppose there is a periodic gauge representative with period $L\mid N$ in each axis, $2\le L\le N$, such that its links satisfy
$$
 U_\mu(-x-\hat\mu)=U_\mu(x)^{-1},\qquad
 \delta=\max_{x,\mu}\|U_\mu(x)-1\|,\qquad L\delta\le c_* .
 \tag{1}
$$
Here $\hat\mu$ is the positive step in direction $\mu$, and $c_*>0$ is an absolute sufficiently small constant. There is an absolute $c>0$ such that in increasing order, including all multiplicities,
$$
 \sigma_i(D(U))\ge c\,\sigma_i(D(1))\qquad (1\le i\le12N^4).
 \tag{2}
$$
Both Dirac matrices use the same antiperiodic temporal seam, periodic spatial spin structure and November half-overlap normalization. The period $L$ may grow with the cutoff. Condition (1) allows nonzero electric and magnetic field strengths.

### The zero at periodic momentum

Decompose by translations through $L$ steps. In a cell with periodic fermion coordinates the fine shifts have phases $e^{ip_\mu}$, with $-\pi/L\le p_\mu<\pi/L$. The allowed $p$ are drawn from the spatial periodic and temporal antiperiodic momentum grid of the full lattice. We may evaluate the finite cell symbol at every real $p$, including zero. Write $D_U(p)$ for the half overlap in this cell. The free harmonics in the cell have momenta $q=p+2\pi k/L$ modulo $2\pi$, with $k$ in the dual period-$L$ lattice. The [free symbol](free_anchor.md) has a single zero, and its singular value is bounded below by a positive constant times the distance to zero on the momentum torus: near zero its squared modulus is $|q|^2/4+O(|q|^4)$ by the displayed free symbol there, and away from zero its continuous modulus is strictly positive.

The normalized overlap and its first $p$ derivatives differ from their free values by at most $C\delta$ in operator norm, uniformly in $p,L$. Indeed each term of the nearest-neighbor Wilson stencil and its first $p$ derivative change by at most $C\delta$. The free Hermitian Wilson kernel has spectrum in $[-7,-1]\cup[1,7]$ for all these real phases. A fixed contour around the positive band stays a fixed distance from the perturbed spectrum. The resolvent identity gives an $O(\delta)$ bound for the change of its positive projection. Its differentiated integrand is a resolvent times the differentiated kernel times a resolvent; telescoping the three factors gives the same bound. The November half overlap is the affine spin transform of that projection. [November sign convention, lines 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63)

Let $P$ be the orthogonal projector onto the twelve constant spin-colour rows of this cell, and $F=1-P$. The nonconstant free harmonics have momentum distance at least $\pi/L$ for every $p$ in the cell Brillouin zone. The complementary block $A=FD_U(p)F|_F$ is therefore invertible with $\|A^{-1}\|\le C L$ when $c_*$ is small. Every singular value of $A$ is at least one half of the corresponding free complement value, by the $C\delta$ perturbation and singular-value min–max. Both cross blocks $P D_U F,F D_U P$ and their first derivatives have norm at most $C\delta$, since the free blocks are identically zero.

Form the Schur matrix on the constant coordinates,
$$
 S=P D_U P-P D_U F\,A^{-1}F D_U P .
$$
The cell operator has $\gamma_5$-Hermiticity, so $S^*=\gamma_5 S\gamma_5$ as $P,F$ are spin trivial. If $Jv=v-A^{-1}F D_U P v$ for $v$ in the constant subspace, then $D_U Jv=S v$ in that subspace and $J^*D_U J=S$. Applying $J^*(\cdot)J$ to $D_U+D_U^*=2D_U^*D_U$ yields $S+S^*=2S^*S$. At $p=0$ the inversion in (1), acting on spinors by $v(x)\mapsto\gamma_5 v(-x)$, commutes with the Wilson matrix: the covariant shifts interchange with their inverses, and each spin gamma changes sign. It commutes also with the half overlap by polar functional calculus. On the constant subspace it acts by $\gamma_5$, so $S(0)$ commutes with $\gamma_5$. Thus $S(0)$ is Hermitian and $S(0)^2=S(0)$. Its norm is at most $C\delta+C L\delta^2$ by the free zero and the cross-block bound. Taking $c_*$ small makes this less than one, proving $S(0)=0$ exactly.

### The size of the cone and the physical source

Differentiating the Schur formula and using $\|\partial A^{-1}\|\le CL^2$ gives
$$
 \|\partial_{p_\mu}[S(p)-P D_1(p)P]\|
 \le C(\delta+L\delta^2+L^2\delta^2),
$$
where $D_1$ denotes the identity-link symbol. Integrate along the segment from zero to $p$ and use the exact zero of both matrices there. The right side can be made an arbitrarily small constant times $|p|$ after integration. The free constant harmonic has all twelve singular values equal and at least $c|p|$. Therefore the ordered singular values of $S(p)$ dominate one half of the free values for $c_*$ sufficiently small. The exact Gaussian elimination factors $D_U$ into $\operatorname{diag}(S,A)$ multiplied on the left and right by unit triangular block matrices with cross terms $P D_U F A^{-1}$ and $A^{-1}F D_U P$, respectively. Their inverses have norm at most $1+C L\delta$. Min–max proves (2) within each block and then after ordering the union of all physical Bloch momenta. The antiperiodic temporal grid yields $\sigma_{\min}(D(U))\ge c/N$.

For the original fixed-rank terminal coefficient $T_B$, $B=N/32$, the [terminal determinant](adaptive_original_terminal_ratio.md) now gives $T_B/p_0\le(c_B+C)^{r/2}$ with $r=12\cdot32^4$ and $c_B=(1-1/B)/2$. There is also a cutoff-independent comparison for the full [compensated physical-mass weight](compensated_massless_endpoint.md), $G_3(m)=p_m^3p_{\sqrt3 m}/p_{\sqrt2m}^3$. For $0\le m\le M/N$ and sufficiently large $N$,
$$
 0\le\log[G_3(m)/p_0]
 \le \tfrac12 m^6\sum_{i\ {\rm singular\ coordinates}}\sigma_i(D(U))^{-6}
 \le C M^6 .
 \tag{3}
$$
The first inequality pair uses $\log[(1+v)^3(1+3v)/(1+2v)^3]\le2v^3$ at $v=m^2(1-\sigma_i^2)/\sigma_i^2$, with the one-quarter power per singular coordinate. For the sum, (2) reduces it to the free grid. In units of $1/N$, the antiperiodic grid has positive minimum distance from zero and at most $C(1+n)^3$ momenta in each distance shell $[n,n+1)$, with twelve spin-colour coordinates per momentum. The series with summand bounded by $C(1+n)^{-3}$ converges and gives $\sum_i\sigma_i^{-6}\le C N^6$. The bounds (2)–(3), after reducing $c$, survive every change of links of maximum chord at most $c'/N$ in the same gauge: the uniform Wilson-contour perturbation is at most $C c'/N$, smaller than half the smallest singular value.

### Exact configurations on the simultaneous energy shell

Take $L=4$, the third Pauli matrix $\sigma_3$ and the links
$$
 U_2(x)=\exp\!\left(i\sigma_3
  [\theta_s\sin(\pi x_1/2)+\theta_t\sin(\pi x_4/2)]\right),
 \qquad U_1=U_3=U_4=1.
$$
They obey (1) at large $N$ when $1-\cos\theta_s=y_s/\beta$ and $1-\cos\theta_t=y_t/\beta$ for fixed $y_s,y_t>0$ with angles in $(0,\pi)$. The first and fourth forward differences of the corresponding sine have values $\pm1$. Thus precisely the $12$- and $42$-orientations have nontrivial plaquettes, with respective deficits $y_s/\beta$ and $y_t/\beta$ on all sites. Consequently $\beta E_{\rm mag}/V=y_s$ and $\beta E_{\rm el}/V=y_t$ exactly. With $y_s=y_t=9/4$ this realizes both [physical limiting means](electric_magnetic_pressure.md) together and (3) holds. No estimate of the probability of the conditions in (1) follows from these two energies.
