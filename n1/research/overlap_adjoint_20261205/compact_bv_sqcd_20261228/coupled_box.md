# Coupled SQCD zero modes on a compact box, with vanishing mass

Here is a second small-coupling theorem. In [localization](localization.md) a fixed scalar gap removed the constant matter modes from the gauge integral. At a mass of order $\sqrt g/N$ the result changes. We obtain a coupled matrix integral, classify both possible logarithms, and prove nonvanishing of the **actual full denominator** for all sufficiently small $g$ on each finite lattice. The scalar gap can be supplied by a superpotential, with no explicit soft scalar mass.

## 1. Prescription and result

Use the compact group, representations, measure and spin cuts of [regulator](regulator.md), including the full algebraic pairs in the Yukawa and superpotential terms. Use the hypercube with even side $N\ge2$, $V=N^4$ and divide each plaquette weight by its value at one as in [localization](localization.md). Take any orthogonal matter representation $W$ of dimension $n$, $E=W_{\mathbb C}$, and $d=\dim G$. For a fixed $G$-invariant holomorphic polynomial $w$ of degree at most three and $\alpha\ge0$, use
$$
 \begin{aligned}
 t&=\alpha g/N^2,\qquad y_\pm=g/\sqrt2,\qquad
 \mathcal W_{N,g}(\phi)=\frac{w(N\sqrt g\,\phi)}{N^3\sqrt g},\\
 V_0(z)&=\alpha\|z\|^2+\|\mu(z)\|^2/2+\|w'(z)\|^2,\qquad
                         V_0(z)\ge c\|z\|^2-C,\quad c>0 .                     \tag{1}
 \end{aligned}
$$
The last inequality is the hypothesis. For example take any one of the following.

* Take $w=0$, $\alpha>0$, retaining the original D-term and the small soft mass.
* Take $\alpha=0$ and $w(z)=m z^T z/2$, $m>0$. This gives paired SQCD with superpotential mass $m\sqrt g/N$ and its **actual Hessian insertion**. No extra scalar mass is needed.
* Take $\alpha=0$ and a cubic with $\mu(z)=w'(z)=0$ only at zero. Then $\mathcal W_{N,g}=g w$ and the group-invariant quartic potential alone suffices. [Examples and a construction](cubic_vacua.md) include paired $SU(N_c)$ below baryon threshold with singlets.

The scalar potential at one site is exactly $N^{-4}V_0(N\sqrt g\,\phi_x)$. In particular the scalar integration converges with every polynomial at each $g>0$ under (1). There is no massless finite-volume assertion here for $w=\alpha=0$ with nonempty matter and a D-flat direction. That case has the [Higgs pole](higgs_limit.md).

Let $K_1=\ker(\mathrm{Ad}\oplus W:G\to O(\mathfrak g\oplus W))$ and $\mathcal F_1$ be the flat links with holonomies in $K_1$. Use the induced metric volume $d\sigma$ there. Define $c_0,l_s,l_a,l,J_c$ and the law $(\mathsf K,\mathsf L,\mathsf Z)$ by [coupled matrix (1)–(6)](coupled_matrix.md). In particular $c_0=\dim K_1$. Write $r_N=3(V-1)d$. At $\mathcal F_1$ use the parallel adjoint and matter frames from a fixed root, leaving the spin cuts in place. Let $d_1,\mathcal Y,P$ be as in [localization (1)](localization.md), $\Delta_{\rm sc}$ the ordinary one-color periodic graph Laplacian with positive sign, and $p_N$ the positive Pfaffian for one free spinor color at identity links including its algebraic partner. The prime on a determinant drops just the constant eigenvalue. Set
$$
 \begin{aligned}
 b'_N &=r_N+2(d-c_0)-n,\\
 A'_N &=\frac{V^{d-c_0}\, N^{2n}\,2^{-l}J_c}{(\operatorname{vol} G)^{4V}}\,
          \frac{(2\pi)^{r_N/2}}{\det(d_1^*d_1|_{\mathcal Y})^{1/2}}\,
                        \frac{p_N^{d+n}}{(\det{}'\Delta_{\rm sc})^n}.
 \end{aligned}                                                               \tag{2}
$$
An empty determinant or empty product is one. All constants are finite, with $A'_N>0$.


**Theorem.** At fixed $N$ as $g\downarrow0$, the full partition function satisfies
$$
  Z_{N,g}\ \sim\ A'_N\operatorname{vol}(\mathcal F_1)\,
                                    g^{b'_N}(\log(1/g))^l .                  \tag{3}
$$
Replacing the fermionic Pfaffian by its absolute value for this comparison gives the **same** asymptotic. Thus the signed prescription is well defined and its integrated phase tends to one. This is not pointwise positivity. The result includes disconnected compact groups.

For the normalized functional the following joint replacements give all moments with continuous link coefficients:
$$
 \begin{array}{rl}
 U &\longrightarrow U^0\text{ sampled by normalized }d\sigma
                                     \text{ on }\mathcal F_1,\\
 F_g &\longrightarrow G_P+N^{-2}\mathsf K,\\
 Z_x=N\sqrt g\,\phi_x &\longrightarrow \mathsf Z,\\
 W(U_{x\mu})\phi_{x+\mu}-\phi_x
       &\longrightarrow \xi_{x+\mu}-\xi_x+N^{-2}\mathsf L_\mu,\\
 \lambda,\psi,X &\longrightarrow
             \text{normalized free massless and algebraic columns at }U^0 .
 \end{array}                                                                 \tag{4}
$$
Use the projected oriented plaquette over $g$ or a smooth cutoff logarithm as in Localization. In (4) the constant tensors refer to the indicated parallel frames. $G_P$ is the independent real Gaussian of covariance $P$ and $\xi$ is an independent mean-zero periodic complex field with normalized density proportional to $\exp(-\|d_0\xi\|^2)$, where $d_0$ is the site coboundary. The fermion replacement is in the exterior sense, with the orientation unchanged. These free factors are independent in parallel frames, conditional on $U^0$. **Do not separate** $\mathsf K,\mathsf L,\mathsf Z$ from one another. Their law is precisely [coupled matrix (6)](coupled_matrix.md#3-exact-leading-law-with-a-confining-potential).

The theorem holds also along families of the coefficients in (1) converging to fixed coefficients with a common coercivity bound. Thus for parameters on a fixed compact set with that bound the asymptotic is uniform, by subsequences and dominated convergence in the reduced matrix integral.

## 2. Suppression of every other flat stratum

Use the chart proof of [localization (3)–(4)](localization.md#2-the-possible-saddles-and-the-dimension-count) on the compact link space. Away from all flat links the Wilson cost is exponential in $1/g^2$. Integrating the finite polynomials after scaling all $\phi$ by $\sqrt g$ costs only powers of $g^{-1}$ under (1). At a flat background $U^0$ let $\mathfrak k$ be its parallel adjoint space and $W_0$ its real parallel matter space at the root. They have dimensions $s,n_0$. They are the respective common fixed spaces of the four holonomies. Thus $W_0$ is $\mathfrak k$-invariant. Use $c',l'$ of [coupled matrix (2)](coupled_matrix.md) for this pair, including its invisible center.

Remove the site rotation in the chart also from the matter variables. Write the nearby links as $\exp(X+Y)U^0$, $X$ parallel harmonic in $\mathfrak k^4$, $Y$ transverse of dimension $3(Vd-s)$. Write
$$
                    \phi=\Phi+\xi,\qquad \Phi\text{ parallel for }U^0,
                               \quad \xi\perp\{\text{parallel columns}\}.
$$
The first term has a constant value $v\in(W_0)_{\mathbb C}$ in the flat frame. The perturbed matter differences $\mathcal D_U\phi$ have expansion
$$
 \begin{aligned}
 \mathcal D_U\phi &= d_{U^0,0}\xi + Xv + E,\\
 \|E\| &\le C_N\left\{(\|X\|+\|Y\|)\|\xi\|
                  +\|X\|\|Xv\|+\|Y\|\|v\|\right\}.                         \tag{5}
 \end{aligned}
$$
The constant copy of $Xv$ on each direction is implicit. Use $\|(\exp X-1-X)v\|\le C\|X\|\|Xv\|$, then the uniform Lipschitz estimate for adding $Y$. The first two leading terms are orthogonal, since a parallel harmonic column has zero covariant divergence. On the perpendicular site space $d_{U^0,0}$ has a positive smallest singular value if that space is nonzero. These facts hold even at a non-toral flat tuple.

Set $z=N\sqrt g\,v$. The full potential is at least $c_N(\|z\|^2+g\|\xi\|^2)-C_N$ by (1). The region $\|z\|>\epsilon/\sqrt g$ costs $O(g^{-C_N}e^{-c_{N,\epsilon}/g})$ by this estimate alone, with any of the allowed insertions. On its complement shrink the chart and choose $\epsilon$ small. The squared loss $C_N\|Y\|^2\|v\|^2$ in (5) is absorbed by a fraction of the Wilson lower bound $c_N\|Y\|^2/g^2$. Hence the bosonic density is bounded by a fixed constant times
$$
 \exp\left[-c'_N\left\{\frac{\|Y\|^2+Q(X)}{g^2}
                 +\|\xi\|^2+\|Xv\|^2+\|z\|^2\right\}\right] .              \tag{6}
$$
The same holds for absolute values of fixed coefficients after decreasing $c'_N$. Indeed the indicated plaquettes and scalar differences can be absorbed directly into the Wilson and kinetic costs. The scaled scalar coordinates are bounded by $C_N(\|z\|+\sqrt g\|\xi\|)$. Each Yukawa or superpotential Hessian entry is $\sqrt g$ times a polynomial of these with fixed constants, and the overlap and all undivided minors are bounded on the admissible support.

Now use $Y=g y,\ X=\sqrt g\,B/N$ and the scaled parallel matter variable $z$. The $B$ domain fits a ball of radius $C_N/\sqrt g$. The bound [coupled matrix (3)](coupled_matrix.md#2-integrability-of-the-reduced-model), with all invisible directions included, gives the chart cost
$$
 C_N g^{3(Vd-s)+2s-n_0-2c'}(1+\log(1/g))^{l'}
                = C_N g^{b'_N+D}(1+\log(1/g))^{l'}                          \tag{7}
$$
with $D$ of (2) there. Unless $\mathfrak k=\mathfrak g$ and $W_0=W$, either $D>0$ or $D=0$ and $l'<l$. Thus on the complement of **any** open tube of $\mathcal F_1$ the contribution is negligible at the scale (3), by a finite cover of the remaining compact flat set and exponential suppression off that cover. In particular an extra gauge flat direction which acts on the matter cannot simply be integrated with the pure-theory holonomy weight.

## 3. The leading coefficient

The group $K_1$ centralizes $G^0$, with connected component a central subtorus of $G^0$. As in [localization section 3](localization.md#3-dominant-tube-and-leading-constant), the commuting quadruples in $K_1$ are a union of components in $K_1^4$. Thus $\mathcal F_1$ is smooth and compact. It contains at least the identity orbit. In the normal tube, $Y$ has dimension $r_N$ and $X$ takes values in $\mathfrak g_e^4$, the invisible center now belonging to the base of the tube. In the frames at $U^0$ the scalar $\Phi$ is an arbitrary constant, $\xi$ is the ordinary mean-zero field and $d_{U^0,0}=d_0$.

Use the same substitutions as for (7). The gauge volume factor, including the orthonormal harmonic coordinates $\sqrt V X_\mu$, is
$$
          g^{r_N+2(d-c_0)} V^{d-c_0}(\operatorname{vol}G)^{-4V}.
$$
The scalar constant coordinate is $\sqrt V v=N z/\sqrt g$, contributing $(N^2/g)^n d\gamma_n(z)$. The remaining scalar measure is $d\gamma_{n(V-1)}(\xi)$ on the complex mean-zero subspace. The normal Jacobian tends to one. The rescaled Wilson logarithm has leading part $d_1 y+K(B)/N^2$ with the error estimated in Localization. From (5) the leading difference on each link is $d_0\xi+(Bz)/N^2$ with error bounded by
$$
       C_N\{(\|X\|+\|Y\|)\|\xi\|
                         +\|X\|\|Bz\|+\sqrt g\|y\|\|z\|\}.
$$
Both pairs of leading terms are orthogonal in their counting metrics and $V/N^4=1$. The leading scalar potential is $V_0(z)$ since $Z_x=z+N\sqrt g\,\xi_x$. Thus the limiting positive boson weight in the tube is
$$
 \exp[-\|d_1 y\|^2/2-\|d_0\xi\|^2]\,
                   \exp[-Q(B)/2-\|Bz\|^2-V_0(z)].                            \tag{8}
$$

To justify replacing the weight and insertions, restrict first to bounded $\|y\|,\|\xi\|,\|K(B)\|,\|Bz\|,\|z\|$. By (6) and coupled matrix (3) the tails there are uniformly small after dividing by the stated powers and logarithms. On this set $X\to0$ in the dominating measure after division. Indeed the integral for any fixed lower bound $\|X\|\ge\delta>0$ is over $B$ between two fixed multiples of $g^{-1/2}$. It is negligible by the annulus conclusion of coupled matrix section 3, applied to the decreased-coefficient majorant with $B$ restricted to $\mathfrak g_e^4$. All remaining errors in the normal chart, Taylor formulas, collar and spin matrices are small by uniform continuity on the bounded sets and the displayed relative errors. In particular even in a logarithmic factor, smallness of $\sqrt g B$ suffices and a bounded second moment of the bare $B$ is unnecessary.

Apply coupled matrix (6) to (8) with radius proportional to $g^{-1/2}$, giving $2^{-l}J_c$ after logarithmic division. For bounded $y$ the actual normal-tube cutoffs are sandwiched by two such balls. Integral over $y$ gives the determinant and $G_P$ in (2)–(4), while the mean-zero scalar Gaussian gives $(\det{}'\Delta_{\rm sc})^{-n}$. The fermionic polynomial tends to the free one because $g\phi$ and $\mathcal W''$ tend to zero. In the parallel frames both represented holonomies are trivial, so its empty integral is exactly $p_N^{d+n}>0$ on the entire leading manifold. The proof by absolute domination works also for the absolute value of the empty Pfaffian, giving the same leading mass. This proves (2)–(4).


## 4. Two examples with actual observables

Use the squared norms
$$
           X=\|\mathsf Z\|^2,\qquad L=\|\mathsf L\|^2,\qquad
                  H=\|\mathsf K\|^2,\qquad D=\|\mu(\mathsf Z)\|^2.
$$
They can be read using (4). For $L$ for instance, parallel transport the measured matter differences to one common root, take the average over sites for each direction and multiply by $N^2$ before squaring. The mean of the gradient of $\xi$ is zero. Use the analogous curvature reading for $H$. Take $w$ zero or a quadratic mass as above and $\rho=\alpha+|m|^2>0$ in this section only. Then
$$
             \mathbb E(H+L)=2(d-c_0),\qquad
             \mathbb E(L+\rho X+D)=n .                                      \tag{9}
$$
The first is [coupled matrix (7)](coupled_matrix.md). For the second rescale $z$ in the finite ball integral of that note, then differentiate the limiting Laplace identity as there. In particular a logarithm from a charged plane contributes to $L$ even though the corresponding coordinate of $\mathsf Z$ vanishes.

### One circle, $f$ quark pairs

For a primitive defining charge take the angular speed $q=1/\sqrt2$ in the orthonormal link metric. For $f=1$, $c_0=0$, $l_a=1$ and $J_c=2\pi^2 q^{-4}$. One has $X=D=H=0$ and $L$ has the unit-rate gamma law of shape two. In contrast for $f\ge2$ one has $l=0$. Conditional on $z\ne0$ the four $B$ coordinates have weight $e^{-q^2 X|B|^2}$, giving $\pi^2/(q^4 X^2)$. Thus $L$ still has that same law, independent of $z$. In unweighted complex polar measure the share of squared norm in $Q$ has distribution $\mathrm{Beta}(f,f)$ by grouping independent complex Gaussians. The square $u$ of twice this share minus one has distribution $\mathrm{Beta}(1/2,f)$. Consequently
$$
 J_c=\frac{\pi^2}{q^4\Gamma(2f)}
   \int_0^\infty x^{2f-3}e^{-\rho x}
                \mathbb E_u e^{-q^2x^2 u/2}\,dx .                             \tag{10}
$$
Normalize this tilted $x,u$ law to read $X=x$, $D=q^2 x^2 u$. It is singular at zero for $f=1$, precisely the logarithmic case treated separately.

### $SU(2)$ with $f\ge1$ defining pairs

Here $c_0=l=0$, $n=4f$. The centralizer of the leading holonomies is the full group and their action on the defining fields must be trivial, so the leading holonomies themselves are identity. With $T_a=-i\sigma_a/2$, the bracket constant is one. Every fundamental generator combination has squared norm matrix $|B_\mu|^2 I/4$. Therefore $L=x\,\operatorname{tr} BB^T/4$ for $x=\|z\|^2$, using the three-by-four real matrix $B$.

Use the unitary antisymmetric tensor of the doublet to identify each dual column unitarily with a defining column. Write $Z$ for the resulting two-by-$2f$ complex matrix. Its two eigenvalues in $ZZ^\dagger$ have sum $x$ and difference $x\sqrt u$. Then $D=x^2u/4$. In polar measure $u\sim\mathrm{Beta}(3/2,2f-1)$ independently of the radius. Indeed the complex rectangular polar Jacobian contributes the $(2f-2)$nd power of the determinant, and diagonalization the squared eigenvalue gap, giving this density after substitution. Similarly order the eigenvalues of $BB^T$ by $\lambda_1\ge\lambda_2\ge\lambda_3\ge0$. The real three-by-four Jacobian has determinant power zero and one Vandermonde factor. These Jacobians follow by differentiating a singular value decomposition: each rectangular excess direction contributes one singular value per unmatched real direction, a diagonal phase contributes one further power in the complex case, and each two-index left-right rotation pair has absolute determinant $|\sigma_i^2-\sigma_j^2|$ per real component. Passing to the squared singular values removes one power each.

Write $\lambda_3=p,\lambda_2=p+q,\lambda_1=p+q+r$ here with $p,q,r\ge0$. Put
$$
 \begin{aligned}
 A&=3p^2+4pq+q^2,\qquad H=A+(2p+q)r,\\
 L&=(3p+2q+r)x/4,\qquad h=(2p+q)/2+x/4 .
 \end{aligned}
$$
Indeed $H=\sum_{i<j}\lambda_i\lambda_j$. The eigenvalue measure for $dB$ on invariant functions is $4\pi^6 q r(q+r)\,dp\,dq\,dr$. To fix the constant, integrate $e^{-\operatorname{tr} BB^T}$ in Cartesian variables to get $\pi^6$, whereas the three ordered integrals of $q r(q+r)e^{-3p-2q-r}$ give $1/4$. The exact mass follows by integrating $r$:
$$
 \begin{aligned}
 J_c=\frac{4\pi^6}{\Gamma(4f)}
    \int_{x,p,q\ge0}& x^{4f-1}
      e^{-\rho x-A/2-(3p+2q)x/4}
           \mathbb E_u e^{-x^2u/8}\\
       &{}\times q\left(\frac{q}{h^2}+\frac2{h^3}\right)
                       dx\,dp\,dq .                                         \tag{11}
 \end{aligned}
$$
For an extra factor $r$ use $q(2q/h^3+6/h^4)$ in place of the last factor. The normalized integrand and these conditional moments give all four readings in (9). At $f=1$ the isolated $SU(2)$ logarithm in [the pure law](matrix.md) has disappeared. The conditional expectation of $H$ need not have its pure value six. In fact $\mathbb E H<6$ since $L$ is positive almost surely in this integral.

[The numerical calculator](coupled.py) evaluates (10)–(11) and both identities (9) as independent tests. It does not estimate the finite-$g$ error. The law in (4) is a coupled **finite-box** law of bosonic modes with decoupled spin fluctuations. No four-dimensional interacting continuum or supersymmetry of this reduced bosonic probability law is inferred.
