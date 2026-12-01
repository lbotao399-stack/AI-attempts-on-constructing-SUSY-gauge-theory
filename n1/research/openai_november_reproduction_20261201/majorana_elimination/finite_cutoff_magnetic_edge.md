# The finite-volume magnetic spectral edge and the order of limits

Li Botao, human operator. OpenAI Codex, Wilson–Majorana [Issue 107][issue], continuing [42715043][input]. Let $\mu_N$ be the one-slice measure (1) of the [original complete magnetic row](magnetic_row_resolvent.md), with its factor $\beta/N^3$ and the inverse spatial occupation matrix $B_m^{-1}$. Write $H=B_m-(1+m)I$ for the covariant half-Laplacian on the periodic spatial slice. At every *fixed* admitted period $N$ there are positive constants $c_N,C_N,a_N$, independent of $|m|\le1/2592$, such that
$$
 c_N a^{2N^3}\ \le\ \mu_N([0,a])\ \le\ C_N a^{2N^3},
             \qquad 0<a<a_N.                                           \tag{1}
$$
The limiting measure from the November construction comparison instead has leading mass $12a^2/[\pi^2(1+m)]$. Below, the exponent in (1) is calculated directly on the full compact adjoint-link ensemble.

## Positive density on a finite slice

Use the physical transfer $T=M_g K M_g$, where $M_g$ is the boundedly invertible positive spatial and canonical Fock multiplication and $K$ is the Wilson link convolution in [the original transfer, (19)–(25)][transfer]. Its positive definite Fourier blocks imply injectivity also on the Gauss-invariant Hilbert space. For a fixed spatial field $U$ let $B_U$ evaluate $T\psi$ at $U$ for a physical vector $\psi$. This is bounded into a finite Fock fiber: the one-step convolution kernel is continuous on the compact group. The kernel and multiplications make $B_U$ continuous in operator norm in $U$ and $m$ at fixed $N$. For a constant gauge wavefunction with invariant Fock vacuum $\Omega$, $M_g^{-1}\Omega$ is physical and
$$
 B_U M_g^{-1}\Omega=\left(\int K(U,V)\,dV\right) M_g(U)\Omega\ne0 .
$$
The Haar density of the normalized physical slice is
$$
 Z_N^{-1}\operatorname{tr}_{\rm Fock}(B_U T^{N-2}B_U^*).
$$
Indeed integration against a bounded invariant scalar $f(U)$ inserts $T f T$ between the remaining powers in the physical trace, by Parseval for the one-step kernel. The density is gauge invariant, so this identity also identifies it with the invariant density of the original signed slice. Since $T^{N-2}$ is positive and injective, the nonzero map $B_U$ gives a strictly positive density at every $U$. Joint continuity and compactness give a positive minimum and finite maximum over the slice and mass cap at each fixed $N$. This proof retains the ordinary antiperiodic trace for even and odd periods.

## Upper bound from independent spatial holonomies

In a spanning tree gauge the $N^3-1$ tree links are identity. The other $3N^3-(N^3-1)=2N^3+1$ links are the based cycle holonomies. Conditional on the original tree links they are independent Haar matrices for the product Haar spatial measure. The positive upper and lower comparisons just proved transfer Haar event bounds to the physical law at a cost depending on $N$.

Suppose $H$ has an eigenvalue at most $a$. Since $H$ is real symmetric there is a real normalized eigenvector for its smallest eigenvalue. Choose a site where its color length is at least $N^{-3/2}$ and root a predefined tree there. The quadratic form of $H$ is half the sum of squared covariant first differences. Every directed edge error is at most $\sqrt{2a}$. Telescoping on each based cycle, normalizing the root color, and using unitarity shows that a common unit vector $n\in S^2$ is moved by at most $C_N\sqrt a$ by every chord rotation. Allowing the $N^3$ possible roots changes only the constant.

A Euclidean $\sqrt a$-net of $S^2$ has at most $C/a$ points by the area packing of spherical caps. At a nearest net point every displacement increases by at most $2\sqrt a$. For a fixed $n$ and Haar $U\in SU(2)$, $\operatorname{Ad}U\,n$ is uniform on $S^2$: the probability of chordal displacement at most $r\le2$ is $r^2/4$. Independence of the $2N^3+1$ based holonomies, followed by the one union bound over the common axis, gives $C_N a^{2N^3}$. The spectral projection in the definition of $\mu_N$ vanishes off this event. The clovers and $B_m^{-1}$ are bounded at fixed cutoff. This proves the upper side of (1).

## A lower bound on the actual four-leaf source

Use a diagonal spatial field with $U_2(x)=\exp(i\theta(x_1)\sigma_3)$ and the other two directions identity. Choose the periodic increments of $\theta$ to be $\pi/3,\pi/3,-2\pi/3$ on the first three $x_1$ layers and zero on the others. They sum to zero. In the $12$ plane the sum of the sines of the increments is $\sqrt3/2$. Every elementary plaquette occurs in four equally oriented clovers and every diagonal transporter preserves color 3. The absolute overlap of the complete color vector $F_{12}$ with the normalized constant parallel section along color 3 is therefore
$$
  \frac{4}{2N^{3/2}} N^2\left|\sin(\pi/3)+\sin(\pi/3)-\sin(2\pi/3)\right|
  =\sqrt{3N}.
$$
The factor one half converts each quaternion component to the source clover coefficient. The construction has a noncentral adjoint plaquette, hence at least one noncentral chord in any tree gauge. Choose one such chord to set the color axis. Let that first Haar chord vary with its angle in a fixed small interval about its background angle and with its axis free. Relative to this axis, allow every other chord its own fixed small torus phase interval about the background phase and two transverse coordinates of Euclidean length at most $\eta\sqrt a$. For Haar $S^3$, these two transverse quaternion coordinates are uniform on the unit disk. At each transverse pair the polar angle of the remaining two coordinates is uniform on the circle. Each additional chord therefore contributes at least $c_N\eta^2 a$ in Haar measure, also at a background central chord. After a common rotation, the tree-gauge fields in this tube stay close to the stated diagonal background when the fixed intervals and $a$ are small. The axial overlap is bounded below there uniformly by continuity of the complete clover.

Let $v$ be the normalized constant section in the chosen axis in tree gauge. The trial energy is at most $C_N\eta^2 a$, since only the opposite-axis components of a chord move its color. The spectral theorem gives $\|(1-\mathbf1_{[0,a]}(H))v\|\le C_N\eta$. The norm of $F_{12}$ is bounded at fixed $N$. Choose $\eta>0$ small independently of $a,m$; the nonzero axial overlap then gives $\|\mathbf1_{[0,a]}(H)F_{12}\|\ge c_N>0$ on the entire tube. The factor $B_m^{-1}$ is bounded below by $(7+m)^{-1}I$, also on that subspace. The first chord's probability and the fixed-slice density lower bound are positive; the other $2N^3$ independent transverse disks supply the lower power in (1). This argument measures the source itself. It does not substitute the unweighted probability of a small eigenvalue for the magnetic response.

## An explicit upper-end bound at every cutoff

At the other spectral edge the shape of the original clover gives a direct bound, including the finite prefix. Let $w_{ij}(x)$ be the imaginary quaternion vector of the positive elementary $ij$ plaquette based at $x$, in the units $2T_c$ of the source generators $T_c=-i\sigma_c/2$, and let $T_i$ be the forward spatial shift transporting an adjoint field at $x+i$ to $x$. Before integrating, the complete clover equals
$$
 F_{ij}=\tfrac12(I+T_i^*)(I+T_j^*)w_{ij}
       =\tfrac12(I+T_j^*)(I+T_i^*)w_{ij}.
$$
Here $U_P-U_P^\dagger$ has components $4w_{ij}$ in the basis $T_c$, and the clover prefactor is $1/8$. The two single shifts transport the neighboring leaves. For the diagonally opposite lower corner, the two transport paths differ by that corner's plaquette holonomy. Conjugation by the plaquette fixes its own imaginary vector, so both orders give exactly the remaining leaf. The [finite replay](check_spatial_clover_edges.py) multiplies noncommuting rational link matrices in both orders.

The operator $6I-H$ is half the sum of $(I+T_i)^*(I+T_i)$ over the three axes. For a unit vector $v$ of spectral support in $[6-a,6]$, the two exact orders bound $|\langle v,F_{ij}\rangle|$ by $\|w_{ij}\|$ times the smaller of $\|(I+T_i)v\|$ and $\|(I+T_j)v\|$. The square of that minimum is at most half the sum of their squared norms, hence at most $a$. Taking the supremum over $v$ gives $\|\mathbf1_{[6-a,6]}(H)F_{ij}\|^2\le a\|w_{ij}\|^2$. For $q_P=\operatorname{tr}U_P/2$ one has $|w_{ij}(x)|^2=1-q_P^2\le2(1-q_P)$. The [signed one-slice bound, (15)][tilt], including every spatial plaquette and every admitted cutoff, now gives
$$
 \mu_N([6-a,6])\le\frac{4a\beta}{(7+m-a)N^3}
          \left\langle\sum_{P\;\mathrm{spatial\ plaquettes}}(1-q_P)\right\rangle_m
     \le\frac{408a}{5(7+m-a)},\qquad 0\le a\le6 .
$$
In particular an exact spatial eigenvalue six contributes zero magnetic weight even before thermal averaging.

## Two orders of refinement

At each cap mass $m$, taking $3\mid N$ in the refinement limit, one obtains
$$
 \lim_{N\to\infty}\lim_{a\downarrow0}\frac{\mu_N([0,a])}{a^2}=0,
 \qquad
 \lim_{a\downarrow0}\lim_{N\to\infty}\frac{\mu_N([0,a])}{a^2}
       =\frac{12}{\pi^2(1+m)} .                                       \tag{2}
$$
Likewise, $e_{N,D}$ is the optimal degree-$D$ polynomial error from the [finite-range Ward proof](finite_range_magnetic_ward.md). At fixed $N$ the residual $S_l(x)=(1-x/6)^l(1+lx/6)$ of degree $l+1$ satisfies
$$
 \int S_l^2\,d\mu_N\le C_N l^{-2N^3}.
$$
For example, split $[0,6]$ at $1/l$ and at successive $2^j/l$. On the first bin use (1), extending its upper bound to the full interval by increasing $C_N$. On each subsequent bin apply the same cumulative bound and $(1+2^{j+1}/6)^2\exp(-2^j/3)$ to the squared residual. The sum of the resulting constants converges for fixed $N$. Consequently the fixed-cutoff limit of $D^4 e_{N,D}^2$ is zero, while its refinement-first limit is $15552/[\pi^2(1+m)]$. Equation (1) gives no cutoff-independent transition width between these regimes and no sign for the original signed Ward numerator.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4271504319c9941ac9cf35da1f4a030a2f6145b0
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage25_20261124/source_transfer_theorem.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec76e2aa0a86ae0227c9444f5eb8a4193f58739b/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md
