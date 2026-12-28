# Four-space fields on the matched massless trajectory

This construction retains a **massive vector multiplet** in a limit with vanishing gauge coupling. It uses the scalar scale and the determinant of [Large boxes](sqcd_volume.md). The masses are dynamical random constants in the vacuum law. Below and at the threshold the same physical field labels instead give massless multiplets. The construction uses compact links and one division by the original signed integral. Its microscopic tests avoid the unbounded undifferentiated scalar at unit weight.

## 1. Trajectory and physical source fields

Take any of the models in [Limits section 1](sqcd_limits.md#1-inputs-constants-and-observables), either matched vertex, even $N$, $a\downarrow0$ and physical length $L_a=Na\to\infty$. If $n>3d$ require
$$
        \rho=N^{-2/3}(\log N)^{-1/6},\qquad
                         \rho/a\longrightarrow c\in[0,\infty).
$$
For instance take $a=\ell\rho$ with a fixed length $\ell>0$ to see nonzero physical masses. Use the small-coupling selection in section 5. In particular $g=g_N$ goes to zero sufficiently fast for this construction, without a lower bound on the rate of decay of $g_N$. Denote $t_a=dW(T_a)$ with a color index distinguished from the lattice spacing. We use the following local covariant quantities with physical dimensions $1,2,2,2,3/2,3/2$ respectively:
$$
 \begin{aligned}
   q_x&=\frac{g\phi_x}{a},&
   F_{\mu\nu}&=\frac{F_g^{\rm face}}{a^2},&
   X_\mu&=\frac{W(U_{x\mu})\phi_{x+\mu}-\phi_x}{a^2},\\
   D_x&=\frac{\mu(g\phi_x)}{g a^2},&
   \chi&=\frac{\lambda}{\sqrt2 a^{3/2}},&
   \xi&=\frac{\psi}{\sqrt2 a^{3/2}} .
 \end{aligned}                                                          \tag{1}
$$
Take conjugate scalar columns too. The letter $X_\mu$ here is a scalar gradient with a direction index. The independent spin auxiliaries are denoted $X_\eta$ as usual. The field $D_x$ is the rescaled moment. The algebraic spin operator of Regulator will be written $D_{\rm ov}$. Use the smooth projected oriented plaquette as in [Ward limit](ward_limit.md).

We prove convergence on these two domains.

* Ordered products of elementary slots with joint smooth compact physical smears, including coincident grid sites under the smear.
* Separated local Wick polynomials with the explicit conditional subtractions of section 4, pointwise or smeared on separated compact sets. Fixed covariant finite differences of both kinds of fields are included, with the usual powers of $a^{-1}$.

Include invariant tensors and transport to common roots within a bounded physical testing region lifted away from all seams. Paths of length at most $N^2$ suffice and can be selected afresh for each pair of sites. The local single-site color singlets are a subfamily. A gauge-invariant measurable statistic of the scalar vacuum is obtained already by polynomials of $q_x$ contracted at that site. The physical scalar without the small factor $g$ is **not** a tight elementary field in general. Equations (1) specify the retained source algebra.

## 2. Limit theorem

There is a common diagonal selection with the following normalized four-space laws.

* If $n\le 3d$, then $q=0$. If $n>3d$, use $q=cZ$ with $Z$ distributed as (2) of Large boxes. Thus $\mu(q)=0$, and at $c>0$ the infinitesimal stabilizer is zero almost surely. This is a single random constant shared by every test region. We integrate over the entire cone before projection onto invariant words.
* Conditional on $q$, use the free covariances below in a common color frame. Then take their expectation over $q$. Both the polynomial pairings and conditional Wick prescription use that **same** $q$. For $q=0$ this means a free massless curvature and adjoint spinor, the derivatives of a free complex massless scalar, $D=0$, and a free matter spinor. The scalar field with zero momentum removed enters only by its derivatives.
* For $q\ne0$ the polarizations consist of $d$ vectors with three polarizations each, $d$ real scalars and $2d$ Majorana spinors with mass squares the eigenvalues of $M(q)$, each vector matched to one real scalar and two Majorana spinors. The remaining $n-d$ complex scalar gradient and $n-d$ Majorana columns have zero mass. The combined theory has positive reconstruction and the four charges described in the companion calculation.

Here are precise real normalizations. Write $\mathcal R u=\sqrt2(\operatorname{Re}u,\operatorname{Im}u)$, extending maps between real columns complex linearly in formulas for variations. Let $I$ be multiplication by $i$ on this realification. Define
$$
       J b=\mathcal R(t_b q),\qquad H=I J,\qquad
       J^T J=H^T H=M=M(q),\qquad J^T H=0,
                   \qquad d\mu_q u=H^T\mathcal R u.                     \tag{2}
$$
Here $t_b$ is the infinitesimal action of a real Lie vector $b$. The orthogonality is precisely the zero-moment identity. In momentum space at $p\ne0$, take independent real fields $A,R$ with covariance symbols
$$
   \left(\delta_{\mu\nu}-\frac{p_\mu p_\nu}{p^2}\right)(p^2+M)^{-1},
                   \qquad(p^2+HH^T)^{-1}.
$$
They are a device to specify the following joint covariance,
$$
       F=dA,\qquad \mathcal R X_\mu=\partial_\mu R+J A_\mu,\qquad
                              D=H^T R .                                 \tag{3}
$$
Only the combinations in (3) are being reconstructed. The real position-space variables use the inverse Fourier kernel $e^{ipx}$. The covariance of any two slots in (3) is uniformly bounded in momentum and $q$, by Cauchy–Schwarz for the Euclidean covariance at each momentum and $J^TJ=H^TH=M$.

For the spinors use the complex symmetric matrix
$$
   \mathcal M(q)=\sqrt2
     \begin{pmatrix}0&Y(q)\\Y(q)^T&0\end{pmatrix},
    \qquad Y_{ai}(q)=(q^\dagger i t_a)_i .
$$
The inverse kinetic rule on $\Psi=(\chi,\xi)$ is
$$
    \widehat{\langle\Psi\Psi^T\rangle}(p)
       =-\left(i\gamma_\mu p_\mu+
          P_+\mathcal M(q)+P_-\overline{\mathcal M(q)}\right)^{-1} C^{-1}.
                                                                        \tag{4}
$$
A unitary change $P_+U+P_-\bar U$ on the spin columns with $U^T\mathcal M U=\operatorname{diag}(m_j)$ preserves the kinetic pairing, since it pairs opposite chiralities. It makes (4) the direct sum of $(i\gamma\cdot p-m_j) C^{-1}/(p^2+m_j^2)$ in the new variables. This is the finite-dimensional symmetric singular value decomposition. For example, on each positive eigenspace of $\mathcal M^\dagger\mathcal M$ with eigenvalue $m^2$ the antilinear involution $v\mapsto\overline{\mathcal M v}/m$ is isometric and has a real orthonormal basis of fixed vectors. Append an orthonormal basis of the kernel. The nonzero squared singular values are exactly those of $2YY^\dagger=M$, twice. The norm of (4) is at most $1/|p|$.

One can see the physical bosons without a gauge choice at observation points. For $M>0$ set
$$
    B_\mu=M^{-1/2}J^T\mathcal R X_\mu,\qquad
          s=M^{-1/2}D,\qquad
          P_0=1-JM^{-1}J^T-HM^{-1}H^T .
$$
For each eigenvalue $m^2$ of $M$, $B$ is a Proca field multiplied by $m$, and $s$ a real massive scalar. More explicitly
$$
 \begin{aligned}
     \widehat{\langle B_\mu B_\nu\rangle}
             &=\frac{m^2\delta_{\mu\nu}+p_\mu p_\nu}{p^2+m^2},&
     \widehat{\langle s s\rangle}&=\frac1{p^2+m^2},\\
     dB&=M^{1/2}F,&
     M^{-1/2}H^T\mathcal R X_\mu&=\partial_\mu s .
 \end{aligned}                                                          \tag{5}
$$
In addition $P_0\mathcal R X_\mu$ is a massless real scalar gradient on the $I$-invariant complement of the other two subspaces. These three kinds of bosons are independent. To verify (5), $M^{-1/2}J^T R$ is massless and supplies the longitudinal gradient. Its covariance plus that of the transverse $M^{1/2}A$ gives the first entry in (5), including the longitudinal term. The $H$ projection of $R$ is independent of this sum. One should retain the whole numerator through the Ward calculation.


## 3. Derivation from the finite Gaussian on the regular cone

At the first limit of [Limits (5)–(7)](sqcd_limits.md#3-above-the-threshold) put $q=z_0/a$, which may depend on $N$. Work conditional on $z_0$. The physical gauge potential in that formula is the divergence-free link column divided by $a$, including its harmonic coordinate. Put $R=\mathcal R(w+\nu)/a$, extending the constant normal coordinate to every site. For each nonzero periodic momentum $p$ in physical units write
$$
      k_\mu=\frac{e^{iap_\mu}-1}{a},\qquad K_a=|k|^2 .
$$
The covariance calculation in section 2 is **exact** on this grid with $ip$ replaced by $k$ in derivatives, $p^2$ by $K_a$ and the transverse projector by $1-kk^\dagger/K_a$. The weight per momentum in position space is $L_a^{-4}$. Indeed $M(z_0)=a^2 M(q)$ and the zero-mean real scalar Hessian is $K_a+H H^T$ in physical units. At zero retain all four gauge components with the mass matrix $M$ and only the $H$ scalar subspace. Though the potentials can have inverse small eigenvalues, the three combinations in (3) still have bounded symbols there. This contribution has weight $L_a^{-4}$.

For the spin fields in the basis of (4), first use their **summed** columns. At each AP momentum put
$$
 \begin{aligned}
   S&=D_{\rm ov}(ap)^{-1}-1
           =-\frac{i\gamma\cdot\sin(ap)}{\omega(ap)+k_{\rm W}(ap)},\\
   h&=\tfrac12 a m_j\big(1+\alpha K(ap)^2\big),
                       \qquad k_{\rm W}=K/2-1 .
 \end{aligned}
$$
Here $\omega$ and $K$ use [Matching (2)](sqcd_matching.md#1-what-to-put-in-the-integrand). We use the same index $j$ on the Takagi mass and the corresponding column. The stencil on the gluino leg becomes one scalar multiplier on the whole off-diagonal mass matrix at this momentum. The unperturbed physical and algebraic contractions, with the common $-C^{-1}$ removed, are $1+S$ and $-1$ respectively. The positive chirality mass and its conjugate diagonalize as in (4), simultaneously for every momentum. On the summed slot the contraction with that spin factor still omitted is $S(1+h S)^{-1}$. For the physical slot, a mixed slot and the pure auxiliary slot, respectively, the entries of the block inverse are
$$
   \frac{(1-h)(1+S)}{1+hS},\qquad
   \frac{h(1+S)}{1+hS},\qquad
                 -1-\frac{h}{1+hS}.                                    \tag{6}
$$
All factors commute here. This follows either by multiplying the two by two block inverse or by the rank update from adding $h$ on the sum of the two entries. For the physical symbol multiply the appropriate expression by $-a C^{-1}/2$ on the right, as dictated by the $1/(\sqrt2 a^{3/2})$ in (1) and the grid cell $a^4$.

In the AP chart near zero $S$ is anti-Hermitian with $S^\dagger S=4F(ap)$, and $F(ap)\asymp |ap|^{-2}$. Thus
$$
          \|(1+h S)^{-1}\|\le C\min(1,|ap|/h)
$$
there, with the bound one at $h=0$. It is at most one throughout the zone. The mixed and auxiliary symbols are bounded by $Ca(1+a m_j)$ after physical scaling. The physical and summed symbols differ by at most the same type of bound and tend to (4) at every fixed nonzero physical momentum for a converging background. In particular the algebraic partner decouples at separated points and on joint smooth smears, even though it was indispensable in the determinant sum.

Here are uniform estimates used in removing the cutoff. In dimensionless momentum $p'=ap$, before its physical scaling by $a$, each expression in (6) and the summed one has derivatives of order $j$ bounded by
$$
       C_j(1+\|q\|)^{k_j}\,|p'|^{-1-j}.                               \tag{7}
$$
Use distance to the period lattice. Near zero the $j$-th derivatives of $S$ are $O_j(|p'|^{-1-j})$ and those of $h$ are $O_j(h)$ since the multiplier is smooth and positive. Each differentiated $hS$ in an inverse derivative can be grouped with a neighboring inverse to cost at most $C_j |p'|^{-j}$ by the preceding bound. Away from zero all direct derivatives are polynomially bounded in $m_j\le C\|q\|$ and the inverse itself is bounded. This also covers corners where $S=0$. For (3) the corresponding bound on dimensionless symbols is $C_j |p'|^{-j}$. For example the normalized factors for a mass $m$ are $a m/(K+a^2m^2)^{1/2}$ and $(e^{ip'_\mu}-1)/(K+a^2m^2)^{1/2}$ with this same estimate, and the projection symbols satisfy it as well. Diagonalize $M$ and use orthonormal real frames for $J,H$ to apply these bounds without differentiating eigenvectors. A fixed difference derivative adds one power of momentum and a physical $a^{-1}$.

## 4. Smearing, Wick labels and the other phases

For joint smooth compact tests the symbols and their difference multipliers are uniformly summable against the sampled, rapidly decreasing Fourier tests in the sense of Riemann sums. The bounds at small physical momenta are a constant for (3) and $C(1+\|q\|)^k/|p|$ for spin. The omitted or separately retained zero slots above have vanishing weight. A direct proof of the rapid decay is by discrete summation by parts in each argument, using the actual test support away from seams. Each Wick pairing uses disjoint slots. Thus the low-momentum bounds apply to the joint smear of every pairing, even on overlapping supports. The limits are continuous along converging backgrounds on the regular locus and towards $q=0$ by the unresolved matrix formulas (3)–(4) at $p\ne0$.

For separated kernels the estimates give a useful stronger statement. Replace the near-zero part of each infinite-lattice symbol by multiplying it by $1-\eta(Np')$ with $\eta=1$ near zero and supported in the unit ball. This changes no grid points except the separately handled zero. For a symbol of order $-m$ with $m=0$ for (3) and $1$ for spin, after a total of $j$ difference derivatives, integration of momentum derivatives of order $k>4+j$ costs at most
$$
              C(1+\|q\|)^b N^{k+m-j-4}
$$
before physical scaling, by (7) and its bosonic version. As in [Holonomy (3)](holonomy.md#2-image-errors-without-division-by-a-zero), summing the aliases with indices $\ell+N u$, $u\ne0$, $|\ell|<N/3$ and restoring the missing continuum ball gives an error bounded by $C(1+\|q\|)^b L_a^{m-4-j}$. A nonzero separated physical distance permits convergence of the infinite-lattice term itself. On the region $|p|>R$ of physical momentum, use a smooth partition, integrate by parts $k$ times along a separated component and bound by $C(1+\|q\|)^b R^{4+j-m-k}$ times the reciprocal separation to power $k$. Periodicity cancels the zone boundary terms at lattice separations. The continuum formula has the same tail estimate and on the bounded momentum region ordinary convergence applies. This proves the separated convergence, with uniform polynomial envelopes. The symbol derivatives also give the same argument for local differences on either slot.

For local Wick labels subtract all internal pairs with the following finite conditional rule. Transport slots to the label root. Evaluate the covariance on the ordinary periodic or AP grid above at $q=q_x$ from (1) at that root, using **only nonzero momenta**. Use the finite operators of (3) and (6) with the same offsets and differences, and the ordinary Wick pair signs including odd reversal. Leave every factor of $q_x$ unpaired. These are admissible coefficients of the original lattice integral. To define them away from the cone use $J,H$ of (2), $M=J^TJ$, the two independent nonzero-mode covariance matrices of section 3 and their combinations in (3) directly, with no need for $J^T H=0$. Use the original symmetric mass $\mathcal M(q_x)$ for the spin blocks. The rank update remains valid by singular value decomposition there. All entries are smooth real functions of the scalar components, gauge covariant and of polynomial growth at fixed $N$. This follows also from the inverse matrices at nonzero momenta and the uniform invertibility of the spin update. It avoids a choice of eigenvector at a repeated eigenvalue. In the first limit the coefficients are evaluated at the shared $q$ in a parallel frame. The omitted zero contributes $O(L_a^{-4})$ or zero. Every internal pair then cancels in the Wick expansion up to these bounded vanishing terms, with no singular unpaired self-contraction left. This defines local subtractions by actual root fields in the integral, without conditioning on an unavailable global background before taking the limit.

For the high-flavor regime use [Large boxes (2)](sqcd_volume.md#1-limit-and-an-observable-with-a-closed-distribution) to integrate all the polynomial envelopes, since $q=(\rho/a) Z$. The convergence towards $c=0$ is covered by (7) and the same real formulas at nonzero momenta. This proves the limits claimed there.

At and below threshold, (4), (10) and (12) of [Limits](sqcd_limits.md) give $q=0$ already in the first limit. Every extra term in $F,X,D$ is a constant random column of physical size $L_a^{-2}$ with bounded moments after that factor is removed. In (4) this follows by absorbing powers of the three quadratic terms into the integrable density defining $J_0$. In (10) combine $\beta,\nu$ with $\theta$ as shown there. Given the angle, the norm-squared Gaussian exponents in (9) give the bounds directly, even close to a singular angle. The same proof for the one-pair exception uses $\kappa^2\|t\|^2$. These columns vanish under the stated tests, also in the partially Wick-subtracted products by conditioning on them and expanding each slot. All other terms have the massless free estimates just proved. This completes the second limit in every case.


## 5. A single sequence of actual compact integrals

At fixed $N$ the slots of (1), their finite differences, the contractions in section 4 and all path tensors are bounded by polynomials of the variables in [Stability](sqcd_stability.md). Each of the conditional subtraction functions is continuous and polynomially bounded on that same fixed box. Thus the finite-dimensional limit of every ordered coefficient used above follows from Limits and its absolute estimates by truncation. The common denominator is positive for all small $g$ on that box.

As in [Singlets section 2](singlets.md#2-one-selection-for-all-source-coefficients), take all lists of at most $N$ elementary or local slots expanded to total degree at most $N$, with at most $N$ differences per slot, arbitrary site, color and spin components, and transports of length at most $N^2$. Include all partitions used by the subtractions with their prescribed coefficients. Use the elementary forward and backward stencils and linear combinations afterwards. This finite list requires no bound on the complexity of evaluating the targets. Require an absolute error below $e^{-N^3}$ from each **normalized** first-limit coefficient. For instance take the first dyadic $g\le e^{-N}$ satisfying all strict inequalities and the positive-denominator test. Such a value exists. It is possible to append other finite lists for which the same fixed-box convergence has been proved, in particular the Ward rows in the companion calculation. This is an existence prescription. It supplies no comparison with a specified logarithmic interacting running coupling.

A fixed joint test and its difference and profile sums use only polynomially many sites in $N$, with coefficients bounded by powers of $a^{-1}\le N$ eventually. Even expanding finitely many paths in components costs at most $\exp(C N^2)$. Thus the selection error vanishes in all the stated tests. The conditional argument then evaluates their common limit. This is why the mixture is the one determined by the **signed normalization**. No deleted background or independent division by a configuration Pfaffian occurs in constructing the sequence.
