# Simultaneous index changes on arbitrarily many separated masks

Issue #305, C14, original zero-mass adjoint overlap. Li Botao, operator. OpenAI Codex, derivation. Use the exact running slope $\beta=3\log N/\pi^2$, the size cutoff $m_N=\lfloor\alpha\log N/\log\log N\rfloor$, $0<\alpha<14/15$, and the low-energy threshold $\eta=(\log\log N)^{-1/2}$ from [the one-mask bound](charged_fillings_vacuum_units.md). Here $m_N$ counts edges; the gluino bare mass is zero.

Choose an unordered collection of $J$ connected masks, each of at most $m_N$ edges, with disjoint sets of incident unit four-cubes $R_i$. Fix their common exterior. Require a **single** supported neutral reference $U_0$ satisfying both inverse bounds (1) of the one-mask proof with the same fixed $A$ on every variable edge and $E_{R_i}(U_0)\le\eta$ on each mask. At an outgoing field, replacing just mask $i$ of $U_0$ by its outgoing values yields a supported hybrid field, since no plaquette contains varied edges from two masks. Define an individual change to mean a nonzero index on that hybrid. The criterion is independent of the choice of qualifying reference. Indeed the signed cell-charge difference is supported on $R_i$ and its sum is an integer in units $\nu/4$. For two references, the hybrid made from one low filling and the other reference differs from its latter baseline by a cell-charge integral bounded in modulus by $2\eta/(9\pi^2/5)<1$ on $R_i$. The other masks do not enter its cell functions there. Thus the low baseline integral over each $R_i$ is unique.

Let $\mathcal U_{\ge h}$ be the union over all such collections of size $J\ge h\ge1$ of the fields for which **every** selected mask changes individually. The original top weight and massless vacuum partition satisfy, for a sequence $\epsilon_N\to0$ independent of $J,h$,
$$
 \frac{\displaystyle\int_{\mathcal U_{\ge h}}T_b\,d\mu_\beta}{Z_0}
 \le C_{A,r}\sum_{J\ge h}\frac{
       (N^{-7/5+3\alpha/2+\epsilon_N})^J}{J!}.                         \tag{1}
$$
The possible signed changes can cancel in the total index. No shape, sign, or outgoing spectral data are prescribed beyond the changed index on each selected mask. These events are measurable on the compact closed collar: for each finite collection all mixed configurations and their continuous integer indices can be tested on a compact set of references and outputs and then projected to the outputs. The bound holds for the absolute integrands of the complete fixed terminal source algebra with its fixed algebra constant.

## Lower vacuum integral uniform in the total number of changed edges

Write $M$ for the total number of varied edges, $M\le Jm_N$. The one-mask argument gives $T_b(V)\le p(U_0)\exp[C_A(M+r)]$ throughout all supported fillings. For the lower bound on the vacuum integral, vary the $M$ raw links in fixed real three-coordinate exponential cubes, of side proportional to $\delta=\beta^{-1/2}$ around the reference. Choose the side so the individual Lie algebra norm is at most $\delta$. Every real point in these cubes stays inside the strictly positive affected gauge collar for large $N$. Each affected face starts with chord at most $\sqrt{2\eta}$. For a tuple of those Lie algebra elements $v$, replace each multiplier by $\exp(z v_e)$ on the left of its reference link, with one common complex scalar $z$. Continue reversed and represented hops by their group inverses and the complex adjoint representation. Throughout $|z|\le2$ the change of each Wilson shift is at most $C\delta$ and hence the entire Wilson operator changes by at most $C\delta$, uniformly in $M$. On this disc the reference positive-band contour defines the holomorphic continuation $D(z)$ with resolvents bounded on $\Gamma$ by a Neumann series. It agrees with the original operator on the real segment.

The marked endpoint and Hilbert–Schmidt argument in (3) of the one-mask proof gives $\|D(U_0)^{-1}(D(z)-D(U_0))\|_1\le C_A M\delta$ throughout the disc. It needs only the reference marked columns and the outgoing Wilson contour bound. The normalized Pfaffian $f(z)=\operatorname{Pf}(CD(z))/\operatorname{Pf}(CD(U_0))$ is holomorphic since the transpose skew relation on the real segment continues entrywise. We have $f(0)=1$, $f(s)\ge0$ for real $0\le s\le1$, and $\sup_{|z|\le2}|f(z)|\le B=\exp(C_A M\delta)$ by squaring and applying the determinant bound. The following elementary estimate controls the mean along the real ray even for extensive $M$.

Use $n=2+\lceil\log_2 B\rceil$ equally spaced interpolation nodes $s_i$ on $[1/4,1/2]$, including its endpoints. At zero the absolute sum of their Lagrange weights is at most $[4(n-1)]^{n-1}/(n-1)!\le(4e)^{n-1}$: bound each numerator by $(1/2)^{n-1}$ and sum the reciprocal factorials from the spacings. The contour remainder on $|z|=3/2$ at zero is at most $B\,2^{-n}$, since $|s_i|/|z-s_i|\le1/2$. Thus a real node has $f(s_i)\ge(3/4)(4e)^{1-n}$. Cauchy's derivative estimate gives $|f'(s)|\le2B$ on this interval. Integrating on the available side of the node for length at least a fixed constant times $f(s_i)/B$ now yields
$$
 \int_{1/4}^{1/2}f(s)\,ds\ge\exp[-C(1+\log B)] .
$$
Indeed one side has length at least $1/8$, and $f(s_i)\le B$. This proof allows zeros of the Pfaffian on the ray.

Integrate the ray inequality over all $v$ in the product cubes in Lebesgue coordinates. At each $s$, changing variables to $sv$ costs at most $4^{3M}$, and its smaller cube lies in the original one. Nonnegativity thus gives a lower integral of $p(V)$ on the original real cubes at least
$$
 p(U_0)(c\delta)^{3M}\exp[-C_A(1+M\delta)] .
$$
The Haar coordinate densities contribute fixed factors per link absorbed into $c$. This estimate has no upper restriction on $J$. In particular it does not require the relative physical Dirac perturbation to have operator norm less than one over the full cube.

## Action, normalization and counting

The gauge exponent on these lower cubes changes from the reference by at most $C\sqrt{\beta M J\eta}+CM$. This follows by summing the affected squared chords, whose initial energy is at most $\sum_i E_{R_i}(U_0)\le J\eta$. The ratios of convolution weights cost at most $C M$ in the log. On the numerator event each individual hybrid has a nonzero integer change. The cellwise action bound gives a cost at least $9\pi^2/5-2\eta$ on each $R_i$. The disjointness and the equality of all other plaquettes make the full Wilson increment at least $J(9\pi^2/5-2\eta)$. The lower vacuum integral and upper top integral at this common exterior therefore have ratio, in the order top over vacuum, at most
$$
 C_{A,r}\exp\!\left[-J\beta(9\pi^2/5-2\eta)
 +\tfrac32 M\log\beta+C_A M+C\sqrt{\beta M J\eta}\right].
$$
The bound is uniform in the choice of reference, hence holds for every eligible exterior. Multiply by the unchanged gauge factors and integrate there; bounding its integrated denominator by $Z_0$ costs a factor one. There are at most $(4N^4C^{m_N})^J/J!$ unordered collections, by the connected-mask walk count and disjointness. Since $\sqrt{\beta M J\eta}\le J\sqrt{\beta m_N\eta}$, every subleading per-mask error divided by $\log N$ tends to zero uniformly in $J$. This proves (1).

In particular both isolated charged patches and collections of opposite local charges covered by this test have vanishing terminal source integral in the original vacuum units. A global bound on the complement requires control of the exterior or of the massless source on fields without these reference estimates.
