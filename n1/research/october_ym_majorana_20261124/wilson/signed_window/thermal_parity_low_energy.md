# Opposite-parity thermal weights at all vanishing Wilson masses

Use the positive physical Wilson–Majorana transfer $T_m$ with periodic spatial spin and the ordinary antiperiodic thermal trace on the original $N^4$ lattice, $g^2=K/\log N$ for fixed $K>0$. For every real $m_N\to0$ let $p_+,p_-$ be the probabilities of the even and odd fermion-parity subspaces in $\rho=T_{m_N}^N/\operatorname{Tr}_{\rm phys}T_{m_N}^N$. Then
$$
          \lim_{N\to\infty}\frac{-\log\min(p_+,p_-)}N=0 .
                                                                    \tag{1}
$$
In the original exclusion interval $-c_{24}g^2/2\le m_N\le 1/2592$, the common vacuum-degree constant $c_{24}$ and the spin-structure comparison give, eventually,
$$
     c_K(\log N)^2\le -\log p_- =o(N),\qquad p_+\longrightarrow1.
                                                                    \tag{2}
$$
The upper probability estimate in (2) is [the one-sided Wilson marginal, §5, commit ecf4bf1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ecf4bf18270a3bc73b8352c063baa08c694e0895/n1/research/wilson_local_gauge_marginal/README.md#5-spin-structures-and-the-odd-thermal-sector). Equation (2) uses $m_N\to0$ in addition to that interval. The left inequality follows there from $p_-\le C_K e^{-c'_K(\log N)^2}$ after decreasing the constant. The probabilities are thermal traces over entire parity sectors.

**The actual force insertion.** At each fixed spatial site the [original clover force divided by $g$ after its Schwinger–Dyson replacement](full_clover_ward_force_review.md) has finitely many odd, uniformly bounded, single-slice cubic spin components $B$. At a separation $s$ of the two resulting slice times, write $G(s)$ for the sum of $\operatorname{Tr}(\rho^{1-s/N}B^\dagger\rho^{s/N}B)$ over them. This is the reflected force pairing divided by $g^2$ with the fixed offset for the original padding. For an odd operator each of the two parity summands connects opposite parities; trace Hölder gives
$$
 G(s)\le C\big[p_+^{1-s/N}p_-^{s/N}+p_-^{1-s/N}p_+^{s/N}\big].
$$
Use the lower $G(s)\ge cL_N^{-11}\exp[-C N/L_N]$ of the force calculation at $s=\lfloor N/2\rfloor$, where $L_N\to\infty$, $L_N\le\sqrt N$. Each term in brackets is at most $\min(p_+,p_-)^{(N-1)/(2N)}$. Hence $-\log\min(p_+,p_-)\le C[N/L_N+\log(1+L_N)]$, proving (1).

**An on-site test with no gauge links.** In the physical Fock representation choose one canonical spin component and, at one spatial site, take its three self-adjoint Majorana rows $c_i+c_i^\dagger$, with $i=1,2,3$ the adjoint-color basis label and $c_i$ the canonical annihilator. Their ordered product is a physical odd unitary. Indeed the three rows square to the identity and anticommute for distinct labels, and their product transforms by the determinant of the adjoint color rotation, which is one. Its adjoint equals minus the product. This physical test uses the canonical observable algebra of the positive transfer.

Let $\lambda_i>0$ denote its transfer eigenvalues in a joint eigenbasis with parity, and $w_i=\lambda_i^N/\operatorname{Tr}T_{m_N}^N$. For an odd unitary $B$ the transition weight from state $i$ to state $j$ is $w_i|B_{ji}|^2$, of total mass one. The ratio $x=\lambda_j/\lambda_i$ has nonnegative integer moments equal to $\operatorname{Tr}(\rho^{1-s/N}B^\dagger\rho^{s/N}B)$ at integer $s\le N$. For each fixed physical canonical word used here, the [fixed-offset singlet theorem](signed_multitime_gluino_singlets.md) applies to both orientations and their canonical rows, including exact equal-time multiplication. It gives convergence of every fixed moment to the original free infinite Wilson value. The first moment gives tightness on $[0,\infty)$, the next higher moment gives uniform integrability of each fixed power, and the free limiting measure is supported on $[0,1]$. Its moments determine it there and force every candidate limit to vanish on $(1,\infty)$. This proves weak convergence for each fixed word.

For the on-site product the free state it creates from the vacuum has three one-particle excitations, one for each distinct color. The free Bogoliubov coefficients are bounded by the canonical normalization; each color row creates a vector of norm one since it is a self-adjoint unitary. Near zero momentum the positive-energy spin projectors have a nonzero limit on an open cone for a suitable fixed self-adjoint canonical spin row. Indeed the first-order massless Wilson Hamiltonian has positive and negative projectors exchanged at opposite spatial directions, each of rank half, so any nonzero fixed row has nonzero positive projection on at least one such cone. The first-order symbols are the spatial Clifford matrices and the scalar Wilson term begins in degree two. The energy $E_{\rm f}(p)$ at small spatial momentum $p$ lies between $c|p|$ and $C|p|$, with its only zero at the origin. A ball of radius $\omega$ therefore gives one-color spectral mass at most $C\omega^3$, and the open cone restricted to any fixed small radial interval in units of $\omega$ gives a lower $c\omega^3$. Colors have independent free measures and no within-word contractions. The limiting three-color transition mass on $0<-\log x<\omega$ is thus between $c\omega^9$ and $C\omega^9$. The endpoints have no free atoms since the nonzero dispersion is nonconstant real analytic off the origin. For each sufficiently small fixed $\omega>0$ these same bounds hold for the limit of the actual thermal weight at every real $m_N\to0$.

**Thermal states with a nearby opposite-parity transition.** There are odd physical unitaries $B_N$ and positive $\omega_N\downarrow0$ for which
$$
 \sum_{\substack{i,j\ {\rm thermal\ states}\\
       |\log(\lambda_i/\lambda_j)|<\omega_N}}
     w_i |(B_N)_{ji}|^2\longrightarrow1 .                          \tag{3}
$$
Take a spatial cube of $R^3$ sites and the real normalized Dirichlet ground profile
$$
 f_R(y)=\left(\frac{2}{R+1}\right)^{3/2}
        \prod_{j\ {\rm spatial\ axes}}\sin\frac{\pi y_j}{R+1},
   \qquad y\in\{1,\ldots,R\}^3 ,
$$
extended by zero. Transport each canonical color row in the preceding construction along a fixed spatial tree to the cube root and sum against $f_R$. At a fixed gauge field the three resulting coefficient rows are orthonormal because each transport is an orthogonal adjoint rotation and $\|f_R\|_2=1$. The exact fiberwise Clifford relations and the root color contraction therefore give an odd unitary $B_R$ on the gauge-invariant Hilbert space, with $B_R^\dagger=-B_R$. The $R=1$ construction recovers the on-site test.

At flat links the free momentum amplitude in each color has the additional multiplier $\widehat f_R(p)$. The free dispersion is at most $C(\sum_{j\ {\rm axes}}4\sin^2(p_j/2))^{1/2}$ on the entire Brillouin torus by its massless zero and continuity. The bounded pole projectors, Parseval, and the exact discrete Dirichlet energy $12\sin^2(\pi/(2(R+1)))$ imply that the expected free single-particle energy in its normalized state is at most $C/R$. The total three-particle mean is at most $C/R$. For fixed $R$ the free weight with energy at least $\omega$ is at most $C/(R\omega)$ by Markov's inequality. Convergence of the actual fixed-$R$ transition measure transfers this bound to the limit outside $e^{-\omega}<x<e^{\omega}$; neither endpoint has a free atom. Taking $R=j^3,\omega=1/j$ for integers $j\ge2$, choose increasing cutoff thresholds so this complement costs at most $C/j^2$ at every subsequent cutoff for that fixed box. They may also be chosen with $R\le\sqrt N$. The resulting piecewise choice gives (3). The construction requires no presumed rate of convergence for a growing physical support.

For either parity let $p_{\pm,\mathrm{near}}$ be the thermal probability of states of that parity incident to at least one nonzero matrix element of $B_N$ satisfying the window of (3). The sum $p_{+,\mathrm{near}}+p_{-,\mathrm{near}}$ tends to one. Each of its two terms separately satisfies
$$
    p_{\pm,\mathrm{near}}
       \ge \frac{1-o(1)}{1+e^{N\omega_N}} .                        \tag{4}
$$
Indeed the portion of (3) starting in the designated parity is at most $p_{\pm,\mathrm{near}}$ by column normalization. For the portion ending there, the weights obey $w_i/w_j\le e^{N\omega_N}$ on the window; row normalization bounds it by $e^{N\omega_N}p_{\pm,\mathrm{near}}$. This proves (4), including when the designated parity is rare.

In the exclusion interval a complementary bound holds uniformly for every bounded odd $B$ with $\|B\|\le1$. The same row and column argument at any $\omega>0$ bounds its window mass by $(1+e^{N\omega})p_-$. Thus, for some fixed $a_K>0$, the entire transition weight with $|\log(\lambda_i/\lambda_j)|<a_K(\log N)^2/N$ is at most $C_K e^{-a_K(\log N)^2}$. Equations (3)–(4) concern differences of fine transfer energies sampled by the physical thermal trace. A ground-state parity splitting or a zero of the physical fitted Ward mass would require additional information.
