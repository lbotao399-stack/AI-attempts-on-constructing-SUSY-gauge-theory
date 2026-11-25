# Arbitrary local gauge histories on one full physical Wilson time step

Use the one-antiperiodic Wilson sea with $\beta=4\log N/K$, fixed $K>0$, and any real $m_N\to0$. Select $q\ge1$ distinct spatial bonds $E$, with $q$ fixed and no restriction on their incidences. Observe all these spatial group elements at both ends of one time step and all temporal group elements at their vertices. The original normalized signed marginal satisfies

$$
 1\le \|\sigma\|_{\rm TV}\le\exp[C_{q,K}\beta^2\log(2+\beta)].         \tag{1}
$$

In particular the bound includes the full internal links of every fixed spatial cube over two consecutive time slices. It holds for any bounded joint test of these fundamental links and gives $N^{-1}\log\|\sigma\|_{\rm TV}\to0$. With $r_j=\lambda_1/\lambda_{2j+1}$ in the [actual positive electric state](critical_mass_physical_electric_local_variation.md), one has, for some $\epsilon_q>0$,

$$
      \mathbb E_{\rm el}\prod_{a\in E}r_{j_a}^{1+\epsilon_q}
              \le\exp[C_{q,K}\beta^2\log(2+\beta)].                    \tag{2}
$$

**Mixing of one high spin in one step.** Fix a maximal marked spin $h=j_e$, and a threshold $J$ between $\theta h$ and $2\theta h$ as in [the component argument](critical_mass_physical_slab_forest.md), with $h\ge C_{q,K}\beta^2$ and $\theta$ chosen below. Let $S$ be the union of components of spins above $J$ meeting $E$, $s=|S|$, and $P$ the neutral spectral projector specifying all spins on $S$ and the boundary condition that its adjacent exterior spins are at most $J$. An additional marked edge outside $S$ has spin at most $J$ on the event under consideration; this last restriction may be dropped after bounding its inverse weight by $r_J$ (or its Bessel upper). Write $L=K_{\rm el}^{1/2}V K_{\rm el}^{1/2}$ and $Z=\operatorname{Tr}_{\rm phys}L^N$. Delete all slice interactions of the bonds incident to vertices of $S$, as in [the original component clipping](signed_electric_casimir_tail.md). Its resulting multiplier $V_c$ does not depend on those group variables and $e^{-C\beta s}V_c\le V\le e^{C\beta s}V_c$. Set $L_c=K_{\rm el}^{1/2}V_c K_{\rm el}^{1/2}$ and $X=V_c^{1/2}K_{\rm el}^{1/2}$. Its polar factor $W$ in $X=W L_c^{1/2}$ commutes with $P$ and with any projection $P_l$ on spin $l$ of $e$, as $X,X^*$ do. On the physical space,

$$
 P L P_l=P L_c^{1/2}\,[P W^*V_c^{-1/2}V V_c^{-1/2} W P_l]\,L_c^{1/2}P_l .   \tag{3}
$$

The bracket has norm at most $e^{C\beta s}a(h,l)$ with $a(h,l)\le1$ and, when $l<h/2$,

$$
                     a(h,l)\le e^{-c h\log(h/\beta)} .                \tag{4}
$$

To verify the extra estimate, the [exact Fock product (2)](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) has bounded polynomial degree in the fundamental quaternion on one link, uniformly in volume. Its middle occupation matrix entries are complementary minors of $B_m$, by the cofactor identity for $\det B_m\,\Gamma(B_m^{-1})$. Only a bounded number of one-particle rows depend on this link. In each pair shear, remove the part on this link; the remaining pure pair generator commutes with it. The removed generator uses a bounded number of canonical modes, hence its exponential is a polynomial of bounded degree. All affected adjoint entries are quadratic in the quaternion. Congruence by the cut Fock half-inverse preserves this degree and bounds the relative Fock multiplier on the real group by $e^{Cs}$ by the cut comparison. The deleted Wilson plaquettes that involve this fixed link give a scalar factor $e^{\beta b(u)}$ where $b$ is affine linear in its quaternion coordinates and $|b(u)|\le C$ uniformly, since the other links are fixed. All other deleted scalars cost at most $e^{C\beta s}$. A Taylor truncation of this one exponential at degree $n$ gives a total operator-norm error at most $e^{C\beta s}(C\beta)^{n+1}/(n+1)!$ uniformly in the unmarked spatial coordinates. Multiplication by a polynomial of degree $n+C_0$ in the fundamental coordinates shifts the spin by at most $(n+C_0)/2$ by Clebsch–Gordan. Take $n=\lfloor h/2\rfloor-C_0-1$ when $l<h/2$. The truncated block vanishes and the factorial bound gives (4). This bound can be taken on the full Hilbert space before the physical compression.

**An extra thermal suppression with the original Gauss projection.** Put $p(P)=\operatorname{Tr}(P L^N)/Z$, $p_l=\operatorname{Tr}(P_l L^N)/Z$ and $z(P)=(\operatorname{Tr}(P L_c^N)/Z)^{1/N}$. Since $P$ commutes with $L_c$, the original single-step Hölder comparison gives $p(P)\le e^{C\beta s}z(P)$. In the identity

$$
   p(P)=Z^{-1}\sum_{l\;\mathrm{spins\ on}\ e}
               \operatorname{Tr}(P L P_l L^{N-1}P)
$$

split $L^{N-1}$ into two equal powers. Use (3), with Schatten exponents $2N$ on the two cut half-steps and $2N/(N-1)$ on the two long factors. Compression Jensen on $P_l L^{(N-1)/2}$ and $L^{(N-1)/2}P$ gives respectively $(Z p_l)^{(N-1)/(2N)}$ and $(Z p(P))^{(N-1)/(2N)}$. The short $P$-factor costs $(\operatorname{Tr}P L_c^N)^{1/(2N)}$. Dropping $P_l$ in the other short norm costs at most $(e^{C\beta sN}Z)^{1/(2N)}$ by cut min–max. All exponents sum to one. Hence

$$
 p(P)\le e^{C\beta s} z(P)^{1-1/(2N)}
    \sum_{l\;\mathrm{spins\ on}\ e} a(h,l)p_l^{(N-1)/(2N)}
 \le e^{C\beta s-c' h\log(h/\beta)}z(P)^{1-1/(2N)} .                \tag{5}
$$

In the first inequality insert the single-step bound for $p(P)$ on the right. For $l<h/2$ sum at most $2h+1$ terms using (4). For $l\ge h/2$, the [one-bond thermal tail](critical_mass_physical_electric_local_variation.md) gives $p_l\le C e^{-c l\log(l/\beta)}$ after enlarging the constant in the lower threshold for $h$. The sum converges with the exponent shown. The original spectral identity follows first with bounded partial spin sums, then by strong convergence in the finite-volume trace.

**Paying every modified bond.** The [physical clipped-sector comparison](critical_mass_physical_slab_forest.md) preceding its Bessel bound gives

$$
 z(P)\le e^{C\beta s+C\sum_{a\in S}\log(2+j_a)}
                \prod_{a\in S}\lambda_{2j_a+1}/\lambda_{2j_a^{\rm cap}+1} ,
 \qquad j_a^{\rm cap}\in\{J,J+1/2\}.                                \tag{6}
$$

The denominator is the full physical $Z$. For its verification the cut partition is compared below to $Z$ by slice min–max, all exterior and low boundary labels are retained, and every high connected component is capped with its Gauss parity. Multiply (5)–(6) by the displayed weight in (2), bounding low marked spins by their common Bessel upper. After cancellation on high marked edges the log cost from all marks is bounded by

$$
 2h\log(h/\beta)[q(\epsilon_q+1/(2N))+2q(1+\epsilon_q)\theta+o(1)] .
$$

Choose $\epsilon_q,\theta$ small enough that this is less than $c'h\log(h/\beta)/3$. Here $o(1)$ is uniform for $h\ge C_{q,K}\beta^2$. For the unmarked excess $U=\sum_{a\in S\setminus E}(j_a-J)$ the remaining kinetic factors have log at most $-(2-1/N)\log(4J/\beta)(U-s/2)$. The same nested-level count used for a [forest](critical_mass_physical_slab_forest.md) gives an eligible $J$ with $U\ge D(s/2-q)$, $D=\lceil A_q(\beta+\log(2+h))\rceil$, independently of the presence of cycles in $E$. For $s\ge4q$ this absorbs the $C\beta s+C s\log(2+h)$ terms, the $CU/(2+J)$ in the multiplicity bound, and leaves $-U-C_1s$ for any fixed $C_1$. For $s<4q$ use a small part of the spare $h\log(h/\beta)$ to pay the bounded number of such overheads and leave the same $-U-C_1s$. The weighted upper for each eligible labeled union therefore has a further $-c''h\log(h/\beta)$ in its logarithm. The number of anchored shapes of size $s$ is at most $C_q^s$. Summing $e^{-U}$ over the unmarked excess labels, the polynomially many marked labels and eligible levels, and then all $h$ proves a bounded upper tail. On the low region $h<C_{q,K}\beta^2$ the elementary Bessel lower bounds give (2). Finally the [full one-step kernel Schur inequality (5)](critical_mass_physical_slab_forest.md) holds for any finite bond set; it bounds the variation on the actual links, including temporal coordinates restored by gauge averaging, by $\mathbb E\prod r_{j_a}$. This proves (1).
