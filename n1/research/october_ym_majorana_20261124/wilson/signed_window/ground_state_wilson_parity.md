# The true transfer ground state and its opposite-parity spectrum

Take the original Wilson–Majorana physical transfer $T$ on the periodic spatial cube of $M=N^3$ sites, with $g^2=K/\log N$, $K>0$, and any real sequence $m_N\to0$. Write $\Lambda=\|T\|$, $Q=T/\Lambda$, and $P$ for the spectral projector at $\Lambda$. Its normalized finite-rank trace is the ground state used below. If $\Lambda_+,\Lambda_-$ are the two largest transfer eigenvalues in the even and odd fermion-parity sectors, then
$$
             |\log(\Lambda_+/\Lambda_-)|\longrightarrow0 .
\tag{1}
$$
The entire [fixed-gap canonical singlet hierarchy](signed_multitime_gluino_singlets.md) evaluated in this ground state converges to the massless infinite free Wilson vacuum. In particular the ground-state spectral measure of the local physical odd unitary $i(c_1+c_1^*)(c_2+c_2^*)(c_3+c_3^*)$, with one fixed spin component and the three adjoint color components at one site, converges to the three-particle measure in the [free spectral calculation](three_gluino_transfer_spectrum.md). The time unit in (1) is one fine transfer step.

**Ground Fock excitation density.** At each spatial link configuration write $F$ for the positive canonical slice density and $q=\|F\|$ for its fiber maximum. The [equal-time proof](signed_slice_gluino_hierarchy.md) uses the interpolating transfers replacing $F$ by $F\exp[t(\log q-\log F)]$, $0\le t\le1$; call them $T_t$, with common normalization and $T_0=T$. At cubic thermal period $N$, its pressure comparison proves
$$
 0\le \log[\operatorname{Tr}T_1^N/\operatorname{Tr}T^N]=o(NM).
$$
The [two-step trace estimate](arbitrary_physical_time_cuts.md) gives $\log\operatorname{Tr}Q^N\le\log\operatorname{Tr}Q^2\le CM+C\log(1+\beta)$ for $\beta=4/g^2$. Comparing the largest eigenvalue of $T_1$ to its trace power yields
$$
 0\le\log(\|T_1\|/\Lambda)
 \le N^{-1}\big[\log(\operatorname{Tr}T_1^N/\operatorname{Tr}T^N)
                       +\log\operatorname{Tr}Q^N\big]=o(M).
$$
The lower inequality uses the electric representation and $qI\ge F$. At each fixed spatial lattice let the time extent $n\to\infty$. Positivity, compactness and $\operatorname{Tr}Q^2<\infty$ give $Q^n\to P$ in trace norm by dominated convergence of the eigenvalue series. The same pressure interpolation at extent $n$ gives
$$
 0\le\frac{\operatorname{Tr}[P(\log q-\log F)]}{M\operatorname{Tr}P}
 \le\frac1M\log(\|T_1\|/\Lambda)=o(1).
\tag{2}
$$
Here the derivative at zero of the log trace power is $n$ times the thermal expectation of the displayed excitation in the slice representation, and the forward secant divided by $n$ tends to the displayed log norm ratio. The two limits are taken in this order.

The spatial plaquette estimate (3) of the [rectangular pressure theorem](physical_running_pressure.md) is uniform in the time extent with multiplier $1+(n^{-1}+(nM)^{-1})\log\beta$. Taking $n\to\infty$ at fixed $N$ gives a mean spatial defect at most $C/\beta$ in the ground projector. Every fixed spatial patch is consequently flat in its rooted frame in mean square in the $N\to\infty$ limit. The exact positive-site decomposition (3) of the [equal-time proof](signed_slice_gluino_hierarchy.md), spatial translation invariance of $P$, and (2) bound the sum of canonical excitation squares at each site by $o(1)$. Uniform finite-path approximation to the positive square root of the positive part of the one-particle log conjugation then identifies all limiting annihilators with the flat free positive-energy rows. Their span and its adjoint comprise the infinite one-particle space, since the zero-energy momentum set has measure zero. The canonical anticommutators give the pure free vacuum on every local rooted word. The bounded coherent row maps and their fixed conjugations pass to this limit by the same finite-path approximation. This proves ground convergence at one time, including coincident products.

**Electric shifts in the ground projector.** In the electric representation use the unitarily equivalent normalized maximal-eigenvalue projector, with $d=2j+1$ the representation dimension of one fixed link. Equation (6) of the same [rectangular theorem](physical_running_pressure.md), applied first to bounded truncations and then with $n\to\infty$, yields
$$
 \mathbb E_0\big[\sqrt{1+(d/(2\beta))^2}-1\big]\le C/\beta .
\tag{3}
$$
In particular $d/\beta\to0$ in probability and $\mathbb E_0[(d/\beta)1_{d>a\beta}]\le C_a/\beta$ for each fixed $a>0$. The subscript zero denotes the finite-spatial-volume ground projector at the actual $m_N$.

The [spin clipping proof](signed_electric_casimir_tail.md), through its equation (4), holds at every time extent $n\ge3$ with the same constants. Indeed trace Hölder for the projection specifying a high-spin component uses power $n$ and root $1/n$. Removing the bonds and their adjacent plaquettes costs $e^{C\beta s}$ after taking the root for a component of $s$ edges. Each capped link keeps its parity and the nonzero vertex singlet multiplicities by the same polygon inequalities; their dimension ratios only decrease upon taking that root. The kinetic contributions are raised to $n$ and yield exactly their original one-step ratios. The remaining sum over shapes and labels uses only the fixed-degree spatial graph. First pass to the $n\to\infty$ limit for a bounded truncation of the positive part on the left; on the right the event is a bounded projection. Monotone convergence gives for every integer $J\ge A_0\beta$ and every fixed $h>3$
$$
 \mathbb E_0(j-J)_+\le C_h\beta\Pr_0(j>J)+C_h(2+J)^{-h}.
\tag{4}
$$
With $Y=(j-\lceil A_0\beta\rceil)_+$, multiply (4) at the threshold shifted by $\lceil u\rceil$ by $u^{p-2}$ and integrate $u\ge0$ for integers $p\ge2$. Truncating the integral first, the right side is bounded by $C_{p,h}\beta\mathbb E_0Y^{p-1}+C_{p,h}(1+\beta)^{p-1-h}$ for $h>p+2$. The left side dominates $\mathbb E_0(Y-1)_+^p/[p(p-1)]$ upon removal of the truncation. Starting with (3) gives $\mathbb E_0(Y/\beta)^p\to0$ for every fixed $p$. The remaining bounded range of $d/\beta$ tends to zero in probability by (3). Thus every fixed nonzero moment of $d/\beta$ tends to zero, as required for finite shifts of the electric spins.

**Finite ground time gaps.** Use the ordered transfer correlation $\operatorname{Tr}(P O_1 Q^{t_1} O_2\cdots Q^{t_{s-1}}O_s)/\operatorname{Tr}P$ for the original physical canonical or coherent singlets and fixed nonnegative integer gaps. The [one-step commutator identity](signed_multitime_gluino_singlets.md), with the transfer divided by $\Lambda$, has error $Q^{1/2}\widetilde D Q^{1/2}$. In the electric representation $D=K_\beta^{-1/2}[K_\beta,B]K_\beta^{-1/2}$ for the finite polynomial $B$ approximating the conjugated singlet; $\widetilde D$ is its slice polar conjugate. Each spin-shift coefficient is the difference of the two reciprocal square roots of the product of fixed Bessel ratios. It tends to zero when all participating labels divided by $\beta$ tend to zero, and grows at most as a fixed power of one plus their maximum. Equations (3)–(4) thus give $\langle DD^*\rangle_0+\langle D^*D\rangle_0=o(1)$ by the finite-shift decomposition, including both orientations.

Moving the first operator forward one step places the commutator next to the ground projector on its left. For any remaining bounded word $W$ in multipliers and normalized transfers, Hilbert–Schmidt Cauchy–Schwarz and $PQ^{1/2}=P$ give
$$
 |\operatorname{Tr}(P Q^{1/2}\widetilde D Q^{1/2}W)|/\operatorname{Tr}P
 \le \langle\widetilde D\widetilde D^*\rangle_0^{1/2}\|W\|.
$$
One may first truncate the electric sectors and remove the truncation by (4). The polynomial approximation errors enter before the commutator as bounded row errors times the other bounded multipliers. Moving successively through the fixed gaps therefore collapses the entire word to the same single-time word with powers of the flat conjugation as in the thermal proof. The equal-time ground result evaluates it, proving the full finite-time assertion.

**Ground spectrum.** For the Hermitian odd on-site unitary $O$ above, its ground-to-state spectral law weights the spectral projector of $Q$ by $\operatorname{Tr}(P O\,\cdot\,O)/\operatorname{Tr}P$. Its integer moments on $[0,1]$ converge by the finite-time theorem. Polynomials determine the measure on this compact interval. The limit is the law of $e^{-E}$ with $E$ the sum of the three independent free Wilson energies of the [three-color calculation](three_gluino_transfer_spectrum.md). In particular the limiting mass of $(0,\omega)$ in fine energy has leading coefficient $1/(9!\pi^6)$ at power $\omega^9$ as $\omega\downarrow0$. It is strictly positive for each sufficiently small fixed $\omega>0$. If both parity sectors contain a maximal eigenvector their splitting is zero. Otherwise $P$ is supported in a single parity sector and this positive weight eventually supplies an opposite-parity eigenvalue above $e^{-\omega}\Lambda$. Taking $\omega\downarrow0$ proves (1), also for sequences on which the dominant parity changes.

The spatially transported [odd unitary with a Dirichlet profile](thermal_parity_low_energy.md) has the same ground fixed-profile limit. Its free mean three-particle energy is at most $C/R$ on a cube of side $R$ in fine units. Taking $R=j^3$, energy threshold $1/j$, and then choosing common spatial cutoff thresholds with $R\le\sqrt N$ gives ground spectral mass tending to one in this shrinking energy window for the resulting unitaries. Equation (1) places no rate on the splitting after multiplication by $N/\ell$ at fixed physical side $\ell$.

**A nonperturbative positive-mass lower bound.** At every finite spatial volume, at every $m>0$ and positive gauge stiffness, the largest transfer eigenvalue lies in the even sector and
$$
              \log(\Lambda_+/\Lambda_-)\ge\log(1+m).
\tag{5}
$$
For a fixed spacetime gauge configuration and temporal extent $n\ge3$, denote the oriented adjoint unitary shift by $U_\mu$, including the chosen temporal seam. Its Wilson hop $H_\mu=(I-\gamma_\mu)U_\mu/2+(I+\gamma_\mu)U_\mu^*/2$ is unitary, since its two spin projectors are orthogonal and commute with the shifts. Separate the three spatial hops into the time-diagonal matrix $A=(4+m)I-\sum_{i\;\mathrm{spatial\ axes}}H_i$. Then $\operatorname{Re}A\ge(1+m)I$ and the original operator factors as $D_W=A(I-A^{-1}H_0)$ with $\|A^{-1}H_0\|\le(1+m)^{-1}$. Both real Pfaffians have the same positive orientation by $\operatorname{Re}D_W\ge m I$ and continuity from large mass. The common factor $\det A$ cancels in their log ratio. Each trace in the convergent logarithm series for $I-A^{-1}H_0$ is a closed path in the time variable, taking exactly one forward or backward temporal step in each factor. Switching the temporal seam changes only paths with odd temporal winding, hence only powers at least $n$. The trace bound in dimension $12Mn$, the factor $1/2$ passing from determinant to Pfaffian and the two seam choices give pointwise
$$
 \left|\log\frac{\operatorname{Pf}_{\rm per}}{\operatorname{Pf}_{\rm ant}}\right|
 \le12Mn\sum_{k\ge n\;\mathrm{logarithm\ series}}
                 \frac{(1+m)^{-k}}{k}
 \le\frac{12M(1+m)^{1-n}}{m}.
$$
The physical parity closure gives $2p_-(n)=1-Z_{\rm per}/Z_{\rm ant}$, where $p_-(n)$ is the odd fraction in the ordinary thermal trace. Integrating the pointwise lower ratio bound against the positive antiperiodic measure and using $1-e^{-x}\le x$ shows $p_-(n)\le6M(1+m)^{1-n}/m$. For fixed $M,m$, compactness ensures $p_-(n)^{1/n}\to\Lambda_-/\Lambda$. Thus $\Lambda_-/\Lambda\le(1+m)^{-1}<1$, proving (5). In particular the [positive axial root](positive_axial_zero_decoupling.md), more generally any $m_N\downarrow0$ with $N m_N\to\infty$, has a diverging odd ground energy gap in physical units at fixed side. The fine-unit splitting on this same mass sequence tends to zero by (1).
