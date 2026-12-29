# A compact overlap integral for arbitrary compact Lie groups and vectorlike matter

All statements through section 4 concern the actual finite-dimensional integrals below. A [flat-direction theorem](flat_directions.md) explains the infrared qualification on the scalar measure. The [BV construction](bv.md) uses the same unintegrated densities. The theory lives on a four-torus with even side lengths at least two, $V$ sites, $4V$ positive links, periodic link and scalar fields, and a sign cut for spinors on **each** axis. The flat-direction proof needs only one antiperiodic axis of even length. We use lattice units. Link fields have the global form of the group specified below, with no external 't Hooft twist.

## 1. A simultaneous admissible measure

Take a compact Lie group $G$, a faithful finite-dimensional unitary representation $L$ and an orthonormal real basis $T_a$ for
$\langle X,Y\rangle=-2\operatorname{Re}\operatorname{tr}_L(XY)$
on its Lie algebra, identifying $X$ with $dL(X)$. Put $d=\dim G$. On a product one can use a direct sum of representations and independent Wilson coefficients on the factors when these descend. The formulas use one $g>0$. The list of fermion colors consists of the real adjoint and any finite list of orthogonal representations $W_i$ of the actual group. Zero-dimensional blocks are omitted.

Here is a rule that works without a fundamental representation with a tabulated Dynkin index. Write $b(u)=\exp[-1/(1-u)]$ for $u<1$, zero otherwise. Use
$$
 f(h)=b(240^2\|1-L(h)\|_{\rm HS}^2/2)
       \prod_i b(120^2\|1-W_i(h)\|_{\rm HS}^2),\qquad
 w(h)=\int f(k)f(h^{-1}k)\,dk ,
$$
$$
 W_g(h)=w(h)\exp[(2/g^2)\operatorname{Re}\operatorname{tr}_L h],
 \qquad W(U)=\prod_p W_g(U_p).                                             \tag{1}
$$
The product in $f$ runs over matter blocks only. Here and below Haar measures have total mass one. For $SU(2)$ in the fundamental with no matter this is exactly the [original collar](../gauge_weight.md), since $\|1-h\|_{\rm HS}^2/2=2-\operatorname{Tr}h$. Other groups need a slight sharpening for the adjoint. For general $L$ use **also** the factor $b(120^2\|1-\mathrm{Ad}(h)\|_{\rm HS}^2)$ in $f$, except when the adjoint cap below follows from the first factor alone. In particular omit it in the original $SU(2)$ case. These are choices of bare action. The exponential in (1) expands on $h=\exp X$ as a constant times $\exp[-|X|^2/(2g^2)+O(|X|^4/g^2)]$. The collar has its own finite contribution.

Each matrix coefficient in $w(h_i^{-1}h_j)$ comes from the Gram matrix of translates of $f$. $\operatorname{Re}\operatorname{tr}_L$ is the half sum of two characters, so the exponential series and Schur multiplication give positive type. The weight is nonnegative, smooth, central and positive on a neighborhood of the identity. These statements imply the usual *gauge-only* positive transfer kernel by multiplying the single-link time kernels, projecting onto spatial gauge invariants and placing the square root of the spatial density on both sides. No coupled reflection-positivity claim is used.

If $w(h)>0$, both $W_i(k)$ and $W_i(h^{-1}k)$ are within $1/120$ of the identity in operator norm for some $k$. Thus $\|1-W_i(h)\|_{\rm op}\le1/60$ on the closed support. This also holds for the adjoint with the additional factor. For the special $SU(2)$ choice, the sharper identity $\|1-h\|_{\rm op}^2=2-\operatorname{Tr}h$ gives $\|1-h\|_{\rm op}\le1/120$ and conjugation costs at most twice this. In general the same argument works whenever the chosen faithful cap has this operator bound. No smallness assumption on individual links or on holonomy was made.

For any of these real color spaces $R$ let $T_\mu$ now denote the unitary forward covariant shift including its spin cut. We disambiguate directions $\mu$ from color labels $a$. Put $\Gamma=\mathrm{chir}$ and use the [donor spin basis](../measure_and_chiral.md), $C=-\mathrm{spinJ}\,\Gamma$. Set
$$
 B=-1+\sum_\mu\{1-(T_\mu+T_\mu^\dagger)/2+
                   \gamma_\mu(T_\mu-T_\mu^\dagger)/2\},\quad
 H=\Gamma B,\qquad D_R=(1+\Gamma\,\mathrm{sign}(H))/2 .                       \tag{2}
$$
At fixed plaquette the spin-cut signs cancel. Both orders of two hops differ by at most $1/60$, including the conjugated and reversed orientations. The generic November frame estimate therefore gives
$$
 H^2\ge(1-30/60)I,\quad \|H\|\le13,\quad
 \Gamma D_R+D_R\Gamma=2D_R\Gamma D_R .                                        \tag{3}
$$
For clarity, the six unordered cross terms in $H^2-I$ are each bounded below by $-5\epsilon I$ at switch cost $\epsilon$. The bound leaves room for smooth functional calculus in a neighborhood of the whole support. Weighted expressions with $D_R$ and any finite number of derivatives extend by zero outside that neighborhood. The half in (2) makes the free derivative $i\gamma_\mu/2$.

The exact import is from [November chiral, commit 986dd35e](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF).
[Cliff, lines 12–74](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L12-L74)
gives the spin identities.
[Frame, lines 22–46 and 89–124](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Frame.lean#L89-L124)
uses a finite unitary color representation and cancels the signs in `shiftNear`, `band`.
[Gap, lines 21–48 and 163–235](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L163-L235)
proves `cross_bound`, `gap` and `bounded` for a Wilson frame. The same proof applies to rectangular periods since only the shift hypotheses enter. [Overlap, lines 14–19 and 52–63](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63)
gives the polar involution and `gw`. The donor's fixed chiral representation and Weyl determinant line are outside this import.

## 2. The one-gluino result

Use site, spin, color order with increasing Berezin product integral one. For a real block $R$ of dimension $r$, $D_m=m+(1-m)D_R$, $0\le m\le1$. Then
$$
 A_R=CD_m,\qquad A_R^T=-A_R,\quad
 \overline{A_R}=J^TA_RJ,\quad J=\mathrm{spinJ},\quad \det J=1.
$$
Indeed $D_m J=J\overline{D_m}$ by reality of all color hops, and $D_m^\dagger=\Gamma D_m\Gamma$. This proves both identities by multiplying out $C$. Hence $\operatorname{Pf}A_R$ is real. It is positive at $m=1$ since the spin permutation has sign $(-1)^{6\binom r2 V}=1$ and $(\operatorname{Pf}C_4)^{rV}=(-1)^{rV}=1$. For $m>0$, $D_m$ is $(1+m)I/2$ plus $(1-m)/2$ times a unitary, with singular values in $[m,1]$. Thus
$$
 m^{2rV}\le\operatorname{Pf}A_R\le1,\qquad
 \operatorname{Pf}(CD_R)\ge0 .                                                \tag{4}
$$
At all links one, $D_R$ has no zero since a free zero would have every sine zero and the negative Wilson real part, whereas the antiperiodic even axis excludes both $0$ and $\pi$. In fact $1-D_R$ is also invertible there. Positivity on an open neighborhood and (1) prove $Z>0$ even at zero mass for one adjoint Majorana and for any independent product of such blocks. This works also for central abelian generators, whose adjoint is trivial. There is no inference that a pure torus has an interacting gluino.

A quantitative check can be useful for later estimates. Let $s>0$ be the minimum singular value of the flat $D_R$ over the finitely many massless blocks. If each represented link is within $\delta$ of its flat value, $\|H-H_0\|\le8\delta$. For two Hermitian matrices with gap at least $h$, the difference of signs is bounded by $\|H-H_0\|/h$ by the resolvent difference integrated over the imaginary axis with factor $1/\pi$. Thus on a common neighborhood $B_e$ of the identity with $\delta\le s/(8\sqrt2)$ and all plaquette weights at least $w_*>0$,
$$
 Z_0\ \ge\ |B_e|^{4V}w_*^{6V}(s/2)^{2V\sum_R r} .                             \tag{5}
$$
Here all blocks are massless. One may take $B_e$ small enough by continuity. This bound pays its full volume and mesh cost.

The integration rule for a skew matrix $A$, with the positive exponent and $k$ ordered rows $F_i$ of any color and site dependence, is
$$
 \mathcal I_A(F)
 =\int d\lambda\,e^{\lambda^TA\lambda/2}\prod_{i=1}^k(F_i\lambda)
 =(-1)^{k(k-1)/2}\operatorname{Pf}
       \begin{pmatrix} A & F^T\\-F&0\end{pmatrix} .                            \tag{6}
$$
Odd total degree gives zero. Expanding in auxiliary odd variables ordered after $\lambda$ moves them through $k(k-1)/2$ remaining rows. This derives (6) at all ranks. All equations below can instead be evaluated by exterior multiplication. A vacuum weight zero does not exclude an inserted contribution. At positive mass with no Yukawa mixing the $2j$-row divided bound is $(2j-1)!!m^{-j}\prod\|F_i\|$ by Wick pairing and (4), with no extra volume price. It does not extend to the massless interacting mixture.

### What changes with the group

| Input | How to use the construction | Extra issue for an interacting limit |
|---|---|---|
| $SU(N), SO(N), USp(2N)$ | Faithful defining $L$, real adjoint. $SO(2)$ has abelian algebra. | Spin and global form, sector weights and regulator matching. |
| $Spin(N)$, central quotients | Choose a faithful sum of representations of the chosen group. | A spinor or fundamental on the cover may fail to descend. |
| Compact exceptional groups | A faithful unitary $L$ exists by the compact Lie group representation theorem. Include the adjoint cap. | No replacement of group-dependent RG or topological estimates. |
| Products and tori | Direct sums, bifundamentals and charged pairs obey (1)–(6). | Kinetic mixing for abelian factors, possible free or infrared-free sectors. |

For a quotient, a representation descends precisely when each element identified with one acts trivially. For example a single color fundamental of $SU(N)$ fails this test on $PSU(N)$. The simultaneous action on a bifundamental of two equal-rank factors passes for the diagonal center. A real adjoint is available in either case. This does not sum over arbitrary twisted bundles. Noncompact gauge groups have no normalized compact Haar input here.

## 3. Vectorlike SQCD with exact chiral columns

Let $W$ be a real orthogonal color representation of dimension $n$, $E=W\otimes_{\mathbb R}\mathbb C$. A complex scalar $\phi\in E$ and one complete Majorana spinor $\psi$ in $W$ give $n$ complex scalars and $n$ Weyl species, in Euclidean independent Grassmann coordinates. For SQCD take $W$ to be the underlying real space of $N_f$ copies of a unitary representation $R$. Then $E\simeq (R\oplus\bar R)^{N_f}$ unitarily, $n=2N_f\dim_\mathbb C R$. In the two complex summands the scalars are $Q$ and $\widetilde Q^T$. The latter transforms in the dual. The identification uses $(u,v)\mapsto ((u+iv)/\sqrt2,(u-iv)/\sqrt2)$ in realification coordinates. In particular $Q$ and $\widetilde Q$ are **independent complex fields**. The real slice used in one proof below is only a set of backgrounds. For $SU(N_c)$ take $R=\mathbb C^{N_c}$.

Write $H_a=i\,dW(T_a)$ (Hermitian, purely imaginary, antisymmetric), $\mu_a=\phi^\dagger H_a\phi$. For real $t>0$ and invariant holomorphic superpotential $\mathcal W$ of degree at most three, choose
$$
 S_s=\sum_{x,\mu}\|W(U_{x\mu})\phi_{x+\mu}-\phi_x\|^2
 +\sum_x \left(t\|\phi_x\|^2+\tfrac{g^2}2\sum_a\mu_a(x)^2+
                          \|\mathcal W'(\phi_x)\|^2\right).                    \tag{7}
$$
Here $W(U_e)$ denotes **matter transport** and $W(U)$ in (1) denotes the entire scalar-valued gauge weight. Use $\mathcal W=0$ for massless SQCD. For $SU(N_c)$ and the defining pair, $\mu_a$ is $Q^\dagger H_a Q-\widetilde Q H_a\widetilde Q^\dagger$ summed over flavors. With $\operatorname{tr}(H_a H_b)=\delta_{ab}/2$ on one defining copy, $\sum_a\mu_a^2=(\operatorname{tr}M^2-(\operatorname{tr}M)^2/N_c)/2$, $M=QQ^\dagger-\widetilde Q^\dagger\widetilde Q$. This follows by projecting the Hermitian $M$ onto its traceless part. $t$ is an infrared scalar mass squared in lattice units. It contributes to Ward breaking.

For each $\eta=\lambda,\psi$ add an independent algebraic Grassmann variable $X_\eta$ in the same representation. Give the pair exponent
$$
 \tfrac12\eta^TCD\eta-\tfrac12 X_\eta^T C X_\eta,\qquad
 L_\eta=\eta+X_\eta .
$$
The $X$ Gaussian has integral one in the orientation above and no hopping. In the interacting theory it implements a specific Yukawa regulator. It is not an added propagating flavor. Let $P_\pm=(1\pm\Gamma)/2$. Define
$$
 Y^+_{ai}=(\phi^\dagger H_a)_i,\quad Y^-_{ai}=\overline{Y^+_{ai}},
 \qquad M^+=\mathcal W''(\phi),\quad M^-=\overline{M^+}.
$$
Add to the **positive** exponent, with all fields at $x$,
$$
 \mathcal Y=\sum_{x,\sigma=\pm}\left[
 y_\sigma\sum_{a,i}Y^\sigma_{ai}\,(L_\lambda^a)^T C P_\sigma L_\psi^i+
 \tfrac14\sum_{i,j}M^\sigma_{ij}\,(L_\psi^i)^T C P_\sigma L_\psi^j\right].
                                                                            \tag{8}
$$
Take $y_+=g/\sqrt2,\ y_-=\overline{y_+}$ as a bare convention. In units $\eta_{\rm can}=\eta/\sqrt2$ the leading kinetic symbol is $i\slashed p$, the cross coefficient is $\sqrt2g$ and the Hessian has the usual $1/2$. A simultaneous phase convention on the chiral columns must also be applied to the superpotential and sources. No loop-level matching of these bare choices is assumed. The mass example $\mathcal W=m\phi^T\phi/2$ gives $m\sum_f\widetilde Q_f Q_f$ in the paired basis. An adjoint chiral with $\mathcal W=0$ and three adjoints with $\mathcal W=h\langle\phi_1,[\phi_2,\phi_3]\rangle$ give finite candidates for the matter contents of extended SYM. No enhanced supersymmetry or tuned $h$ follows.

The full density is $W(U)e^{-S_s}$ times the exponential of the two free pairs and (8). $Y^+$ contracts two covariant spinors by the intertwining property of the generators. In the real basis the conjugate intertwines as well. Invariance of $\mathcal W$ gives the Hessian transformation and symmetric flavor pairing. Thus the full skew matrix is gauge covariant by congruence. A site acts with determinant one on the fermion coordinates since the spin multiplicity is four, even for a disconnected orthogonal image. The boson measures are invariant. Use **one** oriented Pfaffian of this whole matrix in (6), with all blocks in the order $\lambda,X_\lambda,\psi,X_\psi$. Physical sources include arbitrary scalar polynomials, mesons, determinant baryons where defined, gauge-dependent fermionic rows, gauge observables, repeated and mixed insertions. The auxiliary variables can be integrated or marked. No separate vacuum Pfaffian or inverse of $1-D$ occurs.

### A finite axial identity including the Yukawa interaction

For each pair with charge $q_\eta$ use the real-parameter infinitesimal change
$$
 \delta\eta=iq_\eta\Gamma[(1-D)\eta+X_\eta],\qquad
 \delta X_\eta=iq_\eta\Gamma D\eta,\qquad
 \delta L_\eta=iq_\eta\Gamma L_\eta .                                          \tag{9}
$$
The $\eta\eta$ term vanishes by (3) and $\Gamma^TC=C\Gamma$. The two cross terms are $X^TC\Gamma D\eta-(\Gamma D\eta)^TC X=0$ since both entries are odd. This is the Majorana version of the auxiliary-field chiral construction of [Lüscher, hep-lat/9802011, section 5](https://arxiv.org/abs/hep-lat/9802011). There is no spectral projection. Put $q_\lambda=1,\ q_\psi=r-1,\ \delta\phi=ir\phi$. For $\mathcal W=0$, (7)–(8) are invariant. The same holds for a superpotential of R-charge two, with separate compatible charges on each real block. Define $\nu_R=\operatorname{Tr}\Gamma(1-D_R)$. Exponentiating (9) gives at fixed $U$
$$
 \mathcal I_U(O\circ e^{\alpha\delta})
 =e^{i\alpha (\nu_{\rm ad}+(r-1)\nu_W)}\mathcal I_U(O),                        \tag{10}
$$
including the scalar integral and every saturated source. The scalar Jacobian is one. The Berezin Jacobian is the inverse exponential by the trace of the block generator. This proves (10) by change of variables. It gives a selection rule even when the empty integral vanishes. For example, for insertions entirely in $L_\eta,\phi,\bar\phi$, their ordinary total charge must equal the displayed index combination. The original $\eta$ rows instead transform by (9).

On a simple factor with a common smooth-sector formula $\nu_R=2T(R)k$, cancellation would give $r=1-C_A/(2N_fT(R_{\rm single}))$, in particular $1-N_c/N_f$. This uses $\operatorname{tr}_R H_aH_b=T(R)\delta_{ab}$, $T(\mathrm{ad})=C_A$. The [simultaneous index theorem](common_index.md) and [sharp test on the actual collar](winding.md) give this cancellation when the full supported Lie algebra satisfies the trace equation. A sufficiently small simultaneous collar works for every rank. There is an explicit large-rank counterexample for the default cap. Equations (3) and (10) alone would not give the required divisibility. In contrast an adjoint chiral has the *identical* matrix as the gluino, so $r=0$ cancels exactly, and three copies with $r=2/3$ cancel even with the cubic superpotential. This is an all-rank chiral statement about the new finite integrals.

The [local current construction](index_current.md) gives an exponentially local improvement of the [R and flavor Ward law](axial_ward.md), including the physical contact terms. The [flavor master action](flavor_bv.md) applies also to unsummed columns, with the [R transformation of the commuting SUSY ghost](rigid_extension.md) necessary in the combined lift.

## 4. Normalization with interacting squarks

Use $d^{2n}\phi/\pi^n$ per site. Every unnormalized coefficient exists for $t>0$. Indeed the finite exterior expansion has polynomial scalar growth, with smooth compact link coefficients, and the real part of the potential supplies Gaussian decay. This also justifies differentiating with respect to the scalar and link variables before integration. At fixed $g$, masses and couplings each coefficient is holomorphic in $\operatorname{Re}t>0$ by the same argument on compact subsets.

**Theorem.** For $\mathcal W=0$, or a homogeneous cubic, the prescribed interacting denominator $Z(t)$ is nonzero at all sufficiently large $t$ and outside a discrete set on $t>0$. In every nonempty interval of positive regulators one can use a single $t$ for all source words. The same result holds with $\mathcal W=m\phi^T\phi/2$, $m\ge0$, and a homogeneous cubic added.

**Proof.** Rescale $\phi=t^{-1/2}z$ for real $t\to\infty$. In $t^{nV}Z(t)$ the Yukawa and cubic Hessian terms disappear in the limit, and the scalar Gaussian has mass squared one. Dominated convergence applies by a fixed polynomial times $e^{-\|z\|^2}$. At $\phi=0$ the free auxiliary integrates to one. For the constant Hessian put $\mu=m/2$. The matter flavor blocks before $C$ are
$$
 \begin{pmatrix} D+\mu & \mu\\ \mu&-1+\mu\end{pmatrix}.
$$
Taking the skew Schur complement for $\mu\ne1$ gives the Pfaffian of $C[\mu+(1-\mu)D]$ with the original orientation, since the factors $(1-\mu)^{2nV}$ cancel. The identity extends polynomially to $\mu=1$. For $\mu>1$ the same reverse triangle argument gives lower singular value one and positivity by continuity from one. By (4)–(5) the limiting integral $Z_\infty$ is strictly positive. Isolated zeros now follow from the identity theorem. $\square$

For any prescribed countable family of lattices and positive target scales $t_j$, one multiplier $u$ arbitrarily close to one gives $Z_j(ut_j)\ne0$ simultaneously. The exceptional set is a countable union of discrete sets. This keeps $g$ and (8) fixed, and permits arbitrarily small scalar regulators. It gives no uniform lower bound on the chosen sequence. The [quantitative selection argument](flat_directions.md#3-a-finite-interval-with-a-guaranteed-denominator) gives a finite search bound at a fixed cutoff. No claim of configuration-wise positivity or of sign cancellation after division is needed.

The finite normalized functional divides by $Z(t)$ **once**, after all link, scalar and Berezin integrations. It includes all generated interactions under pushforward. For massless SQCD at $t=0$ see the [absolute divergence](flat_directions.md), the [signed small-regulator asymptotic for all real representations](higgs_limit.md), and the [boundary regulator](boundary.md). With an invariant supersymmetric mass or an appropriate cubic see [the results without a soft mass](cubic_vacua.md).

For the one-loop mass and quartic mismatch of exactly (7)–(8) at zero superpotential see [Matching](sqcd_matching.md). It also describes a separate range-two choice of Yukawa vertex. [Stability](sqcd_stability.md) establishes finite-box division for the two matched scalar actions, including a prescription with no bare mass.
