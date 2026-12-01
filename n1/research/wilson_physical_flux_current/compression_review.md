# Finite electric representation cutoff on the physical Wilson Hilbert space

Independent check by OpenAI Codex. Keep spatial period $N$, a real Wilson mass $|m|\le1/2592$, and the original antiperiodic thermal direction. Write $M\ge3$ for the thermal period and $T$ for the positive transfer on the gauge-invariant Hilbert space. At fixed $N,m,\beta=4/g^2$, $T$ is independent of $M$. Set $Z(M)=\operatorname{Tr}T^M$ and $\rho_M=T^M/Z(M)$. Assume $b_0\log N\le\beta\le b_1\log N$ at large $N$, with fixed $0<b_0\le b_1$. Constants below may depend on these two bounds.

## Uniform one-slice leakage

The replicated static-pair comparison of [the physical-current proof, Eq. (4)](README.md) uses the $M$th root on this rectangle. The logarithmic static spin cost divided by $M$ is at most $CN^2$: a real one-cut interpolation across the new spatial axis involves exactly $MN^2$ bonds, the normalized bilinear derivative is uniformly bounded, and quantization in the original antiperiodic direction stays positive. The rotated static trace uses a transfer of temporal period $N$, and other spatial periods $M,N,N$; its bounded Polyakov character norms are unchanged. Thus the one-bond probability $Q_M(l)$ of spin $l/2$ is bounded by $\exp[-c l\log(1+l/\beta)]$ whenever $l\log(1+l/\beta)$ exceeds a sufficiently large fixed multiple of $N^2+\beta$ and $l\ge C\beta$. This is uniform for every $M\ge3$.

Choose the integer cutoff $L=\lceil C_0N^2/\log N\rceil$ with $C_0$ sufficiently large and let $P$ be the product of the commuting projections onto $l\le L$ on all $3N^3$ spatial bonds. These projections commute with gauge transformations. Since $\log(1+L/\beta)\ge c_1\log N$ for large $N$, the tail above $L$ is bounded by $e^{-c_2 N^2}e^{-c_3(l-L)\log N}$. The union inequality on the joint electric measurement gives

$$
 \epsilon_M=\operatorname{Tr}[(I-P)\rho_M]\le 3N^3\sum_{l>L}Q_M(l)
   \le \delta_N,\qquad \delta_N=e^{-c_4N^2}.
$$

The range of $P$ in the physical Hilbert space is finite. A kinematic dimension bound is $2^{6N^3}[(L+1)(L+2)(2L+3)/6]^{3N^3}$ before imposing Gauss invariance.

## The thermal state, ground energy, and relative phase-space trace

Write $T_P=PTP$ on this finite range and $Z_P(M)=\operatorname{Tr}T_P^M$. Trace Hölder applied to $(T^{1/2}PT^{1/2})T^{M-1}$ and equality of the nonzero spectra of $T^{1/2}PT^{1/2}$ and $T_P$ give

$$
 (1-\epsilon_M)^M Z(M)\le Z_P(M)\le Z(M).
$$

The upper bound is compression min–max. In the eigenbasis of $T_P$ on $P$, scalar Jensen gives $\langle v,T^{M/2}v\rangle\ge\langle v,Tv\rangle^{M/2}$ for each unit eigenvector $v$. Hence $\operatorname{Tr} T^{M/2}T_P^{M/2}\ge Z_P(M)$. The root fidelity of $\rho_M$ and $\rho_{P,M}=T_P^M/Z_P(M)$ embedded by zero on the complement is at least $\sqrt{Z_P(M)/Z(M)}$. The trace norm of their difference is therefore at most $2\sqrt{1-Z_P(M)/Z(M)}\le2\sqrt{M\delta_N}$. Using $Z(M)$ to normalize the compressed power instead adds at most $M\delta_N$.

Taking $M$th roots of the partition comparison and then $M\to\infty$ at fixed $N,m,\beta$ proves

$$
 (1-\delta_N)\|T\|_{\rm phys}\le\|T_P\|\le\|T\|_{\rm phys}.
$$

This step uses the uniform rectangular tail, independently of the comparison of source insertions at very large $M$. For $z(M)=Z(M)/\|T\|_{\rm phys}^M$ and $z_P(M)=Z_P(M)/\|T_P\|^M$, it follows that

$$
 (1-\delta_N)^M\le z_P(M)/z(M)\le(1-\delta_N)^{-M}.
$$

In particular replacing $z(M)^2/z(N)$ by its finite-matrix analogue changes its logarithm by at most $(2M+N)|\log(1-\delta_N)|$. This transfers the phase-space criterion including the largest eigenvalue normalization. A bound on the growth of the resulting finite-matrix trace with $N$ still requires input.

## Fixed-order separated sources

At the target period first set $M=N$. Write $Q=I-P$ in the remainder of this proof. The Schatten norm $\|QT\|_N^N=\operatorname{Tr}(QT^2Q)^{N/2}$ is at most $\operatorname{Tr}Q T^N=Z(N)\epsilon_N$ by scalar Jensen on the eigenvectors of the compression. Hence

$$
 \|T-T_P\|_N\le2Z(N)^{1/N}\epsilon_N^{1/N},\qquad
 \|Q T^{1/2}\|_{2N}\le Z(N)^{1/(2N)}\epsilon_N^{1/(2N)}.
$$

The second bound follows in the same way from $\operatorname{Tr}(QTQ)^N$. The operator $J$ in the exact physical one-clover one-gluino map is a fixed sum of site CAR operators times left or right derivatives on the two incident links. Sum colors on each bond to keep its map physical. Each bond summand commutes with $P$ and with its bond representation projections $P_l$. On the $l$th sector its operator norm is at most $Cl$. Thus

$$
\|J_{>L}T\|_N\le C Z(N)^{1/N}\sum_{l>L} l\,Q_N(l)^{1/N}
                  \le C Z(N)^{1/N}e^{-cN}.
$$

For the last step the tail above $L$ is at most $e^{-cN}e^{-c(l-L)\log N/N}$ after the $N$th root; its first weighted geometric sum has only polynomial growth. The adjoint bound holds on the other side of $T$. The clipped generator has norm at most $CL$, so the normalized difference between $JT/\sqrt\beta$ and $PJT P/\sqrt\beta$ in Schatten $N$ norm is at most a polynomial in $N$ times $e^{-cN}$, after division by $Z(N)^{1/N}$.

For the other exact canonical marked transfers write $W=T^{1/2}A T^{1/2}$ as in the physical-current proof. The spatial magnetic term and the electric commutator have $\|A\|\le C\sqrt\beta$ by the bounded clover, compact spatial Wilson derivative and half-conjugated CAR estimates. Schatten Hölder gives

$$
 \|W-PWP\|_N\le2\|A\|\,Z(N)^{1/N}\epsilon_N^{1/(2N)}.
$$

The square root here is used to estimate $W$; the finite matrix is the compression of the **exact original insertion**, computable from its kinetic convolution and spatial Fock density. Replacing the square roots in the source definition by those of $T_P$ is unnecessary. All individual exact and compressed marked-transfer norms are bounded by $Z(N)^{1/N}$ times a fixed polynomial in $N$.

Represent the separated correlator by $N$ one-step transfer slots, with a fixed number of exact marked slots. Subtract the completely compressed product by telescoping, then use Schatten Hölder with exponent $N$ on every slot. The at most $N$ terms and fixed marked-slot degree cost a polynomial in $N$; the normalized difference is at most $C_k e^{-c_k N}$. Changing the compressed denominator to $Z_P(N)$ preserves this error by the partition comparison. This applies to ordered current/probe insertions with disjoint original clover transitions and separately normalized spin components. Shared-slab and coincident contacts require their joint insertion map. A fixed polynomial number of separated terms with polynomial coefficients preserves exponential accuracy.

For the scalar coincident Dirac contact the required joint map is already known. In [the temporal clover identity](../wilson_temporal_clover_sources/operator_review.md) take two identical electric planes and contract the colors. Use the exact operator equality $2D^j T D^j=(D^j)^2T+T(D^j)^2-[D^j,[D^j,T]]$. The contracted quadratic generator has operator norm at most $C(1+l_e+l_b)^2$ on a joint incoming/outgoing bond sector, and commutes with the bond cutoffs. On the shell $\max(l_e,l_b)=l$ its squared-label growth costs $C(1+l)^2$, and the full physical probability of the shell is at most $2Q_N(l)$. The preceding geometric sum then still gives exponential accuracy. The double commutator is $K^{1/2}((D^j)^2 B)K^{1/2}$; after summing colors its centered spatial insertion has norm at most $C(1+\beta^2)$ by compactness of the spatial Wilson derivatives and the finite two- and four-row Fock map. The actual common-slab contact also includes $R_e+R_b$ next to $T$ on either side. Its central multiplier on one bond is $1+\partial_\beta\log\lambda_l=l/\beta+I_{l+2}(\beta)/I_{l+1}(\beta)\le1+l/\beta$, so the same tail comparison applies. The magnetic squares are bounded spatial multiplications. This proves exponential compression accuracy for $\sum_{\mu<\nu}|F_{\mu\nu}|^2/g^2$ at one site, including with the other insertions separated from its two adjacent transitions.

For a rectangle replace the Schatten exponent and total number of slots by its actual period $M$. Uniformly for $3\le M\le C N$, the same estimates give $e^{-cN}$ after the polynomial factors. For larger $M$, the period-dependent factors are $\delta_N^{1/(2M)}$ and $\sum_{l>L} l Q_M(l)^{1/M}$; the fixed-$L$ source proof gives no uniform exponential accuracy for unbounded $M$. Enlarging $L$ to make $L\log(1+L/\beta)$ exceed a fixed multiple of $N^2+M[N+\log(2+M)]$ suffices at fixed source order, because it pays the $M$th roots and polynomial prefactors. None of these approximations establishes continuum convergence or supersymmetry restoration.

## Operator norm relative to the physical ground eigenvalue

The spatial ground normalization has a direct rectangular proof. The physical positive thermal transfer comparison gives $Z(M)\ge c^{MN^3}Z_{\rm g}(M)$. Fix a maximal gauge tree and restrict the $3MN^3+1$ remaining links to balls of radius $cg$ about the identity. Their Haar probability is at least $(c_1g^3)^{3MN^3+1}$, and the Wilson weight on that set is at least $e^{-C MN^3}$. Since $\lambda_0(\beta)\le C\beta^{-3/2}$ and $g=2/\sqrt\beta$, taking $M$th roots and then $M\to\infty$ gives $\|T\|_{\rm phys}\ge e^{-CN^3}\lambda_0(\beta)^{3N^3}$. In the other direction the [triangular plaquette Haar coordinates](../../sector_normalization.md) give $3(MN^3-1)$ independent elementary faces and four residual cycle links. Dropping all other pure Wilson weights gives $Z_{\rm g}(M)\le\lambda_0^{3MN^3-3}$. At $M=3$, the uniform Pfaffian bound $9^{6MN^3}$ then implies $z(3)\le e^{CN^3}\lambda_0^{-3}\le Ce^{CN^3}\beta^{9/2}$. Monotonicity of the normalized transfer eigenvalues gives the same coarse upper estimate for $z(M)$ at all $M\ge3$.

There is a stronger approximation, in operator norm relative to the ground transfer eigenvalue, at a larger electric cutoff. Write $n_e=3N^3$ for the spatial bond count. The canonical Fock density lies between $e^{-CN^3}I$ and $e^{CN^3}I$ on the fixed mass interval by its triangular congruence and the spatial Wilson bounds. Hence $T\ge e^{-CN^3} K^{1/2}vK^{1/2}$ and $\|B\|\le e^{CN^3}$. On the invariant pure gauge space tensored with the invariant Fock vacuum, the lower comparison has the norm of $v^{1/2}K v^{1/2}$ times $e^{-CN^3}$. Test this last pure operator with the unit gauge-invariant wavefunction $v^{1/2}/\sqrt{Z_{\rm 3d}(\beta)}$, where $Z_{\rm 3d}(\beta)=\int v(U)dU$ is the three-dimensional pure Wilson partition.

The normalized conditional kernel $K(U,V)/\lambda_0(\beta)^{n_e}$ changes each spatial link by an independent Wilson-distributed increment. All increments lie within class angle $\beta^{-1/2}$ of the identity with probability at least $e^{-CN^3}$, since the Wilson weight on these balls is bounded below and $\lambda_0(\beta)\le C\beta^{-3/2}$. On this event telescoping the four plaquette factors in the Hilbert–Schmidt norm gives $u_p(V)\le 2u_p(U)+C/\beta$. Thus $v(V)\ge e^{-CN^3}v(U)^2$. The Rayleigh quotient is at least

$$
 e^{-CN^3}\lambda_0^{n_e} Z_{\rm 3d}(3\beta)/Z_{\rm 3d}(\beta).
$$

Change the three pure gauge plane couplings one at a time, each time using a transfer with one member axis of that plane as time. The one-link central multipliers satisfy $\lambda_l(\beta)\le3^{3/2}\lambda_l(3\beta)$ by the increasing Bessel ratios and the radial integral comparison at $l=0$, as in the [pure kinetic comparison](../wilson_signed_magnetic_contact/README.md). Congruence by the common spatial weight and min–max apply in three dimensions just as in four. The three changes prove $Z_{\rm 3d}(3\beta)/Z_{\rm 3d}(\beta)\ge e^{-CN^3}$. In particular $\|T\|_{\rm phys}\ge e^{-CN^3}\lambda_0^{n_e}$, uniformly in $\beta\ge4$.

The projection $P$ commutes with $K$, and the full relative kinetic square-root norm on its complement is at most $[\sup_{l>L}\lambda_l/\lambda_0]^{1/2}$ since all single-link ratios are at most one. The factorization of $T$ and the preceding ground lower bound give

$$
 \frac{\|T-PTP\|_{\rm phys}}{\|T\|_{\rm phys}}
 \le 2e^{CN^3}\left[\sup_{l>L}\lambda_l/\lambda_0\right]^{1/2}.
$$

For the running regime, now choose $L=\lceil C_1 N^3/\log N\rceil$. The Bessel factorial estimate shows the last display is at most $e^{-cN^3}$ for sufficiently large $C_1$. For centered marked kernels $K^{1/2} B_O K^{1/2}$, $\|B_O\|\le C\sqrt\beta\|B\|$ for the normalized force and magnetic terms. A kinetic generator commutes with $K$ and $P$ and costs at most a polynomial in its two source labels. On each joint spatial label space write the product of kinetic ratios to power $1/2$ as the product of two copies to power $1/4$. One copy supplies the superexponential tail on the bond above cutoff. On the other copy, its Casimir-root factors are bounded by a fixed polynomial in $\beta$ times the reciprocal of the remaining marginal fourth-root ratio, using the same Bessel estimate beyond $C\beta$ and the trivial bound below. Equivalently, $\sup_l(1+l)^r(\lambda_l/\lambda_0)^{1/4}\le C_r(1+\beta)^r$ for each fixed $r$. This gives $\|W-PWP\|_{\rm phys}/\|T\|_{\rm phys}\le e^{-c'N^3}$ at the larger cutoff for each fixed original mark above. In particular every eigenvalue of the true unmarked transfer (ordered with multiplicity) is within $e^{-cN^3}\|T\|_{\rm phys}$ of the corresponding finite-matrix eigenvalue, padding the latter by zero. This uniform eigenvalue estimate uses only one period's operator and the pure spatial ground comparison.

## Finite sums for the compressed entries

Uniformly for a spatial plaquette set $x=\beta(1+\operatorname{tr}_{\mathbf2}U_p/2)\in[0,2\beta]$. The weight is $e^{-2\beta}e^x$. Replace $e^x$ by $\sum_{j=0}^{d}x^j/j!$ with $d=\lceil C N/\log N\rceil$. Its relative loss is the Poisson upper tail, at most $(2e\beta/(d+1))^{d+1}$ for $d+1>2\beta$. In the stated running regime this is at most $e^{-cN}$. The product over $3N^3$ plaquettes has relative loss $\eta_N\le3N^3e^{-cN}$. This bounds the compressed transfer between $(1-\eta_N)T_P$ and $T_P$. For a marked transfer keep the exact polynomial $D\log v$ multiplying $v$ in the force term; only the common factor $v$ is approximated. In the centered source estimate the error is then the original spatial insertion times a scalar multiplication bounded by $\eta_N$, giving a Schatten-$N$ error at most $C\sqrt\beta\eta_N Z(N)^{1/N}$. For the clipped kinetic generator term use its finite norm $CL/\sqrt\beta$ and the transfer perturbation. Products with a fixed number of marks retain exponentially small error after normalization.

Each spatial Fock coefficient, with its original coincident insertion if present, is a finite Berezin polynomial. The spin-$l/2$ matrix coefficients in a symmetric-power basis are polynomials in the fundamental quaternion. Thus the truncated spatial matrix entries need only the Haar moments of each link. Odd coordinate powers integrate to zero; for the even powers $2r_0,\ldots,2r_3$ normalized Haar on the unit three-sphere gives

$$
\int \prod_{j=0}^3 q_j^{2r_j}dU
=\frac{1}{(1+r_0+r_1+r_2+r_3)!}
  \prod_{j=0}^3\frac{(2r_j)!}{4^{r_j}r_j!}.
$$

This follows by normalizing four independent real Gaussian coordinates to unit radius. The remaining single-link temporal eigenvalues $2e^{-\beta} I_{l+1}(\beta)/\beta$ also have a uniform finite-sum evaluation. Truncate the Bessel series at the same order $d$ after factoring out $(\beta/2)^{l+1}/(l+1)!$. Relative loss is at most $\sum_{j>d}(\beta/2)^{2j}/(j!)^2\le2[e\beta/(2(d+1))]^{2(d+1)}$ at sufficiently large $N$, for every $l\le L$. The total kinetic square-root multiplier on the finite space changes by a commuting factor $D$ with $\|D-I\|\le C N^3 e^{-cN}$. Congruence $W\mapsto D W D$ changes any compressed marked or unmarked Schatten norm by at most $2\|D-I\|\|W\|_N$ in difference since $\|D\|\le1$. These finite formulas address computability at fixed $N$; their matrix dimension grows with the spatial volume.
