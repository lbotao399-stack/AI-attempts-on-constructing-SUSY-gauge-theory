# Physical weight of the soft-pulse mass crossing

Issue 149, Wilson–Majorana B08.3, input `98aa66a`. Li Botao, human operator. OpenAI Codex, calculation. Take $V=N^4$, $\beta=4\log N$ and the mass-independent event $\mathcal U_N$ of the [single-pulse calculation](../reviews/soft_pulse_mass_cap.md). This is the open link-chord tube of radius $\rho=N^{-12}$ about the given representative, saturated under gauge transformations, spacetime translations and fundamental link signs. Its vacuum weight relative to the *complete signed vacuum* satisfies, uniformly over the original cap $|m|\le1/2592$,
$$
 \frac{1}{V\log N}\log\frac{Z_m(\mathcal U_N)}{Z_m}
 \longrightarrow -108.                                               \tag{1}
$$
The same result holds for its probability in the absolute vacuum. Its conditional admissible root obeys $N^4 m_N\to-4\pi^4$. Deleting the event changes either full vacuum-normalized Ward product by at most $\exp[(-108+o(1))V\log N]$ throughout the cap. Each history is deleted and renormalized separately.

## Gauge orbit and vacuum denominator

A quaternion chord ball of radius $s\le1$ has probability Haar between $c s^3$ and $C s^3$, with universal positive constants $c,C$. This follows in polar coordinates on the unit three-sphere by integrating $\sin^2\theta$ up to $2\arcsin(s/2)$. For the lower bound fix a spanning tree, match its links exactly to the representative by recursive gauge transport starting at one vertex, and then restrict all other edges to balls of radius $\rho$. Conditional on the tree the remaining transformed links still have independent Haar law, since both endpoint rotations are fixed. The resulting unflipped tube after gauge saturation has probability at least $(c\rho^3)^{3V+1}$. For the upper bound cover the gauge group at every site by at most $C\rho^{-3}$ balls, using a maximal separated net and the same small-ball bound. Approximating both endpoint rotations changes each link by at most $2\rho$. There are $4V$ links, $2^{4V}$ center choices and $V$ translations. Therefore
$$
 (c\rho^3)^{3V+1}
 \le \Pr_{\rm Haar}(\mathcal U_N)
 \le V\,2^{4V}(C\rho^{-3})^V(C\rho^3)^{4V}.                          \tag{2}
$$
This count uses independent link signs and keeps the continuous gauge redundancy. [Prior spanning-tree lower bound](../reviews/endpoint_rate.md)

The absolute Pfaffian everywhere is at most $(8+1/2592)^{6V}$ from the Wilson operator norm. For the complete *positive*-endpoint vacuum, restrict every link to an identity ball of radius $\beta^{-1/2}$. Its Haar cost is at worst $e^{-6V\log\beta-CV}$. Each plaquette then has price at most $C/\beta$, and $\operatorname{Re}D_{1/2592}\ge I/2592$ gives a Pfaffian at least $(1/2592)^{6V}$. For the rest of the mass cap use the [coherent transfer comparison][transfer] with $m'=1/2592$: at one spatial field its positive Fock factor satisfies
$$
 F_m\le F_{m'}\le \exp[6N^3(m'-m)/(1+m)]F_m.
$$
Conjugation by the common electric operator and Gauss projection preserve these bounds. Compare the individual eigenvalues by min–max and sum their $N$th powers to obtain $Z_m\ge e^{-CV}Z_{m'}$. In particular both the signed and absolute full vacuum have log magnitude $O(V\log\beta)$ uniformly. The absolute vacuum dominates the positive signed partition and has the same uniform upper bound from the Wilson norm.

## Lower bound on the restricted sea

On the tree-gauged unflipped tube in (2) the Wilson action is bounded independently of $N$: the representative plaquettes have chord $O(\varepsilon)$ with $\varepsilon=N^{-2}/\sqrt\beta$, and a tube displacement changes their chord by at most $4\rho$. The [mass-cap proof](../reviews/soft_pulse_mass_cap.md#uniform-control-of-all-masses-and-center-lifts) gives $\|D_{\rm flat}^{-1}\|\le CN$ by summing its bounded intersheet norms. In the representative frame the Wilson operator differs from flat by at most $C/(N\sqrt\beta)$, from the individual link chords. Thus
$$
 |\operatorname{Pf}(CD_m)|\ge
 |\operatorname{Pf}(CD_{\rm flat})|(1-C/\sqrt\beta)^{6V}.
$$
The oriented sign is positive by interpolation. All center lifts, gauge rotations and thermal translations preserve this sign. A direct flat bound avoids a power of $N$ per fermion mode. At spatial momentum $k$ put $a_k=1+m+\sum_{i\;{\rm spatial\ axes}}(1-\cos k_i)>0$ and let $E_k$ be the free temporal pole in the mass-cap proof. At each antiperiodic temporal momentum $p$ the spin-color determinant factor in the absolute Pfaffian is $[2a_k(\cosh E_k-\cos p)]^3$, by the four-spin Clifford determinant and the three adjoint colors. Since $e^{ip}$ runs over the roots of $z^N+1$, the product of the bracket over $p$ is $a_k^N(2+2\cosh(NE_k))\ge a_k^N$. This includes $E_k=0$. Thus the absolute flat Pfaffian is at least $(1-1/2592)^{3V}$. Combining this with the full vacuum bounds and (2) proves (1), including the absolute-law assertion.

For one fixed-link row the absolute *undivided* marked Pfaffian is at most $C_m^V$ times a polynomial in $N$, uniformly even at singular fields: the two-gluino Grassmann coefficient is a complementary Pfaffian of degree $6V-1$, with the appropriate bounded clover and spatial source norms. The minors have operator norm bound $8+1/2592$ before taking the determinant square root. Equations (1)–(2) and the lower bound on $Z_m$ thus bound the discarded marked integral divided by $Z_m$ by $\exp[(-108+o(1))V\log N]$. An unrestricted vacuum-divided row has magnitude at most $\exp[O(V\log\beta)]$ by the same cofactor estimate. Restoring the complement's vacuum divisor and telescoping the two independent rows preserve the exponent. In particular at the positive endpoint the deletion error is negligible in units of the actual squared least spin norm, whose log is $-2Mt+o(N)$. [Physical spin normalization](../reviews/positive_endpoint_frequency.md)

[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/spatial_gap_temporal_fugacity.md
