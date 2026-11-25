# A sharper signed Wilson normalization at every critical-size mass

Li Botao, human operator. Independent calculation by OpenAI Codex. Use the original thermal Wilson–Majorana theory at $V=N^4$ and $\beta=4/g^2=4\log N/K$ with fixed $K>0$. Let $Z_m>0$ be its actual signed partition and $Z_{F_k(m)}$ its unnormalized absolute comass integral on $2k$ gluino rows, including $Z_{F_0(m)}=Z_{\rm abs}(m)$. For each fixed $M$, every real $|m|\le M/\beta$, and $k=o(V)$,
$$
 1\le\frac{Z_{\rm abs}(m)}{Z_m}
    \le \exp[C_M V\beta^{-3/2}(1+\log\beta)^2],\qquad
 \frac{Z_{F_k(m)}}{Z_m}
    \le 2\beta^k\exp[C_M V\beta^{-3/2}(1+\log\beta)^2].            \tag{1}
$$
The same uniform error controls $|\log(Z_m/Z_0)-A V m|$ with the physical massless free scalar tangent $A$ of [the signed vacuum response](signed_mass_vacuum_response.md). This improves the [previous critical sign normalization](critical_mass_sign_cost.md). In particular the new estimate covers the first singular pair at its true negative sea mass.

**One local frame for each resolvent diagonal.** On the common good set of the previous comparison, $H_0\ge c_0/\beta$ and $E/V\le32/\beta$, with $H_0=(D_0+D_0^\dagger)/2$, and with $E$ the unweighted Wilson plaquette energy. Let $G=D_0^{-1}$, $G_r=(D_0+r)^{-1}$, and use a superscript flat for the free thermal inverses. For $0<r\le1$ and below we use the Hilbert–Schmidt norm on spin-color matrices and full finite operators. The prior kinematic heat count gives
$$
       \|G_r\|_{\rm HS}^2\le\|G\|_{\rm HS}^2\le C V(1+\log\beta).
$$
The first inequality follows from $2rH_0+r^2 I\ge0$ on adding positive mass to $D_0^\dagger D_0$. The flat $r=0$ squared trace has the stronger bound $CV$.

For each diagonal site $x$ choose a separate frame at every $x+z$ by transporting along the fixed coordinate-order shortest path from $x$, using centered representatives of the four integer coordinates. This is one genuine site gauge transformation for that particular diagonal comparison. Write $U^x(z,\nu)$ for a positive oriented bond in this frame and $d(z,0)$ for periodic graph distance. Uniformly at each displacement and direction,
$$
 \frac1V\sum_{x\ {\rm sites}}\|\operatorname{Ad}U^x(z,\nu)-I\|_{\rm HS}^2
       \le C(1+d(z,0))^2/\beta .                                    \tag{2}
$$
If no centered-coordinate cut is crossed, the two canonical paths to the endpoints differ after inserting the last step by at most $d(z,0)$ interchanges of coordinate steps, followed by any cancellation of inverse steps along the same axis. Thus the comparison loop is a product of that many conjugated elementary plaquettes, also for negative displacement coordinates. Its squared chord is bounded by the number of interchanges times the sum of their squared chords. For a fixed displacement these faces are translates of one fixed list, so averaging over $x$ bounds the result by $C d(z,0)^2 E/V$. Adjoint chord costs only a fixed multiple of fundamental chord. If a centered-coordinate cut is crossed, $d(z,0)\ge N/2-1$ and boundedness of the adjoint matrix gives (2) directly on the stated logarithmic sequence. Reverse hops obey the same bound at their appropriately shifted displacement. The fermionic thermal seam is identical on both sides and multiplying a hop by its seam sign leaves this bound unchanged.

Write $G_r^{\rm flat}(z)$ for the free matrix between two sites of displacement $z$, up to its common seam sign. Its modulus depends only on $z$. For $N^{-1}\le r\le1$,
$$
 \sum_{z\ {\rm displacements}}(1+d(z,0))^2\|G_r^{\rm flat}(z)\|_{\rm HS}^2
                         \le C(1+|\log r|).                          \tag{3}
$$
Indeed the centered representative of $|z_j|$ is at most $(N/2)|\sin(\pi z_j/N)|$. Parseval therefore bounds the quadratic weight in coordinate $j$ by a fixed multiple of the normalized squared difference quotient of the Fourier symbol under $p\mapsto p+2\pi e_j/N$, a permutation also of the antiperiodic temporal grid. At positive mass the symbol is the inverse of $(r+W(p))I+i\gamma\cdot\sin p$, and its operator norm is at most $C/(r+\operatorname{dist}(p,0))$. Its difference quotient is bounded by $C/(r+\operatorname{dist}(p,0))^2$ by resolvent subtraction and the bounded derivatives of the original symbol. Neighbor distances are comparable after adding $r$ up to a fixed factor since $r\ge1/N$. The squared bound sums over the four-dimensional momentum shells to $C(1+|\log r|)$, including the lowest shell, proving (3).

For each $x$ apply the exact resolvent subtraction for $G_r$ **in the frame rooted at $x$** against $G_r^{\rm flat}$, and take its $x,x$ block trace. Each changed hop at displacement $z$ is bounded by (2), and the flat kernel to $x$ has displacement $z$ up to a unit step. In the double sum Cauchy–Schwarz pairs the total squared full interacting blocks with the total squared products of changed bonds and flat blocks. The former sum is at most $C\|G_r\|_{\rm HS}^2$, because each transformed block norm equals the norm in the original frame even though the frame changes with $x$. By (2)–(3) the latter sum is at most $C V(1+|\log r|)/\beta$. The diagonal trace itself is invariant under each of these individual frame choices. Consequently
$$
 V^{-1}|\operatorname{Tr}(G_r-G_r^{\rm flat})|
       \le C\beta^{-1/2}(1+\log\beta)^{1/2}(1+|\log r|)^{1/2}.
$$
Removing the positive mass on the two sides costs at most $C r(1+\log\beta)$ per site by the full Hilbert–Schmidt bounds. The free mass-zero Riemann sum differs from $A$ by $O(N^{-1})$ in the half-trace normalization. Taking $r=\beta^{-1/2}$ now yields the deterministic good-set estimate
$$
       |(2V)^{-1}\operatorname{Tr}G-A|
                          \le C\beta^{-1/2}(1+\log\beta).             \tag{4}
$$

**The actual signed partition.** For all complex $|z|\le M/\beta$, equations (2) of the [critical Gram proof](critical_mass_ward_gram_lower.md) and its positivity-of-singular-values argument, now with (4), give
$$
 Z_{F_k(z)}/Z_0\le 2\beta^k\exp[AV\operatorname{Re}z+
                                     C_M V\beta^{-3/2}(1+\log\beta)] .
                                                                     \tag{5}
$$
Here the one marked singular pair in that proof is replaced by $k$ marked pairs. The regularized determinant still bounds $\beta^{-k}F_k(z)$ by the product over all paired singular amplitudes. The star argument uses degree at most 24 on every bond at every $k$; the fixed-clip pure comparison loses only $k|\log r_{\rm clip}|$ at its fixed positive clip, which is $o(V)$. If the total complex comass integral already falls below $\beta^k e^{AV\operatorname{Re}z}Z_0$ nothing needs proving. Otherwise the same common-event and positive fraction argument applies, including at $k=0$ and all sequences $k=o(V)$. The squared-resolvent regularization cost is $O_M(V\beta^{-2}(1+\log\beta))$.

The physical vacuum polynomial $Z_z$ is entire and $|Z_z|\le Z_{F_0(z)}$. In the scaled variable $\xi=\beta z$, the entire function
$$
              h_N(\xi)=Z_{\xi/\beta}Z_0^{-1}e^{-A V\xi/\beta}
$$
equals one at the origin. By (5) its log modulus on every fixed disk is at most $C_M V\beta^{-3/2}(1+\log\beta)$. The real-interval Blaschke/Harnack estimate (3) in the same Gram proof supplies, within distance $\beta^{-1}$ of **any** real $|\xi|\le M$, a real $\xi'$ at which $\log |h_N(\xi')|\ge-C_M V\beta^{-3/2}(1+\log\beta)^2$. On the real interval the physical partition is strictly positive. The [bounded actual equal-time scalar insertion](signed_mass_vacuum_response.md) gives $|\partial_m\log Z_m|\le C V$ uniformly there: the derivative is a sum of single-site gauge-invariant two-row coherent insertions of uniformly bounded transfer norm. Thus the change of the tangent-subtracted log between $m=\xi/\beta$ and $m'=\xi'/\beta$ is at most $C V/\beta^2$. This transfers the lower bound to every prescribed real mass, while the upper follows from (5). Restoring it in (5) proves (1).

**Extreme pairs.** In the original ordered paired singular values let $n_u$ count those at most $u$. As in the real critical bound, $F_k\mathbf1_{n_u\ge k+j}\le u^j F_{k+j}$ fieldwise, also at kernels. With $k+j=o(V)$ and $0<u<1/\beta$ this now costs at most
$$
 \frac{\int e^{-\beta E}F_k\mathbf1_{n_u\ge k+j}\,dH}{Z_m}
 \le 2\beta^k (\beta u)^j
             \exp[C_M V\beta^{-3/2}(1+\log\beta)^2].
$$
For each fixed $k$ the first unprotected pair below $u=e^{-aV/\beta^\alpha}$ thus has upper rate at most $-a$ at speed $V/\beta^\alpha$ for every $a>0$, $\alpha<3/2$. For $u=N^{-p}$, $p>0$ fixed, take $j$ a sufficiently large constant times $V\beta^{-5/2}(1+\log\beta)^2$ rounded up. The exceptional normalized weight then decays exponentially at speed $V\beta^{-3/2}(1+\log\beta)^2$, and
$$
        \mathbb E_{F_k}n_{N^{-p}}\le k+C_{M,p,K}V\beta^{-5/2}(1+\log\beta)^2
$$
for each fixed $k$ under its normalized positive comass law since $Z_{F_k}\ge9^{-k}Z_m$ after enlarging the fixed Wilson norm constant if necessary. This reduces the unresolved physical-polynomial-scale low subspace. The new bound is still extensive up to powers of $\log N$; it gives no cutoff-uniform control of the first pair at polynomial energy.
