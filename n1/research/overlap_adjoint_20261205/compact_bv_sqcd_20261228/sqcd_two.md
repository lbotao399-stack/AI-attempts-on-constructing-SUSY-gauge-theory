# A two-color formula across the flavor threshold

Consider the original $SU(N)$ prescription of [Original chiral limit](sqcd_pole.md), with the same simultaneous cap, $g>0$, $y_+=y_-=y>0$, and now
$$
            f\ge N-1,\qquad r=N-2,\qquad b=f-r\ge1 .
$$
Thus $H=SU(2)$ and the residual matter has $b$ defining pairs. In particular one flavor remains at $f=N-1$, two at $f=N$. There is no added scalar pin or mass in the residual coefficient. We compute the limit, including its normalization, at fixed even lattice. The result by itself makes no claim of nonvanishing of a signed two-color integral.

## 1. What has to be computed in two colors

Use $\mathcal D(c)$ of [Rank (1)](sqcd_rank.md), with $\gamma(c)=\sum_x c_x$, and $\mathcal S_\pm$ of [Original chiral limit (1)](sqcd_pole.md). Fix $j>0$. Insert
$$
     \mathcal O=\left(\prod_{\ell=1}^j\mathcal D(c_\ell)\right)
                         \mathcal R,\qquad
     \mathcal R=\prod_{i=1}^u\mathcal S_+(a_i)
                    \prod_{i=1}^v\mathcal S_-(a'_i),\qquad
                     u-v=(N-f)j .                                 \tag{1}
$$
Here $u,v$ are nonnegative integers and the tests are fixed. One may multiply by a continuous gauge-invariant link test $F$ and a continuous gauge-invariant test $A$ of the scaled root with at most polynomial growth. For the latter assume invariance under the scalar phase, for example a function of the singular values of the scaled meson. The two-angle calculation of [Meson angle (3)](sqcd_phase.md) gives $\kappa=j$ after the scalar integral at fixed links. Indeed the two charges are $2fj+2(u-v),2fj$, and the required indices are $2N\kappa,2f\kappa$. The result below also applies directly to the **restricted** integral at $\kappa=j$, with no charge condition on $u,v$ or $A$.

Embed $H$ in the last two colors. Write $\mathfrak m=\mathfrak{su}(N)\ominus\mathfrak h$, $k=\dim\mathfrak m=N^2-4$, $m=m_r=r(2f-r)$ and $n'=4b$. Define
$$
 T_{r,j}=\begin{cases}
      \displaystyle\prod_{\sigma_i>0}\sigma_i(1-D_{\mathfrak m}),
       &\kappa(h)=j,\quad\dim_{\mathbb C}\ker(1-D_{\mathfrak m})=2rj,\\
      0,&\text{otherwise}.
      \end{cases}                                                  \tag{2}
$$
Use the singular values in that product. If $r=0$ this is the indicator of the sector. For a two-color word $\mathcal P$ write
$$
 \mathcal H_j[\mathcal P]=
   \int_{H^{4V}}\!\!dh\,\mathcal W_g(h)\,T_{r,j}(h)
       \int\!d\mu_{\rm sc}(w)\, e^{-K_H(w)-g^2\|\mu_H(w)\|^2/2}
                                      I_{h,w}^{H,b}(\mathcal P).     \tag{3}
$$
The plaquette weight is the **inherited** one. Here $d\mu_{\rm sc}$ is ordinary Lebesgue divided by $\pi^{n' V}$, $K_H$ is the original scalar hopping energy, and $I^{H,b}$ is the full undivided doubled spin integral with the inherited Yukawa coupling. The word can include bosons. Below $\mathcal D_b$ and $\mathcal R_H$ mean respectively (1) of Rank with $b$ flavors and the gluino factors of (1) with the $H$ color sum. The restriction and $T_{r,j}$ matter in (3). At nonzero index the hopping energy controls **all** the residual squarks uniformly on this fixed box. This follows either from (3) of Rank with two colors or by compactness, since even one nonzero parallel defining vector would trivialize the holonomies. Thus (3) is absolutely convergent for all polynomial insertions.

Use $\mathcal M_r$ for the quotient of D-flat pairs of joint rank $r$ by $SU(N)$ with horizontal Riemannian measure, including a point at $r=0$. Set $c_G=\operatorname{vol}G/\operatorname{vol}H$, $p_0=p_{\mathbf1}(1)$, and use the tree cofactor $\tau_\Lambda$ of [Small mass (2)](higgs_limit.md). Define
$$
 \begin{aligned}
  \mathcal I_r(A)&=\int_{\mathcal M_r} e^{-V\|q\|^2} A(q)\,d{\rm vol},\\
  C_r(A)&=\pi^{-(k+m)V}\left(\frac{\sqrt{2\pi}}{2g}\right)^{kV}
       \pi^{2kV+m(V-1)}\tau_\Lambda^{-m}\,
                  y^{4kV}c_G^{-3V}p_0^m\,\mathcal I_r(A).
 \end{aligned}                                                     \tag{4}
$$
Let $C_{\rm vac}>0$ be the **large-group** coefficient of [Small mass (2)](higgs_limit.md). With $\Delta$ of [Rank (2)](sqcd_rank.md) one has
$$
 \boxed{\displaystyle
 \lim_{t\downarrow0}t^{-\Delta}
   \left\langle F A\,\mathcal O\right\rangle_t
  =\frac{C_r(A)}{C_{\rm vac}}\left(\frac2{y^2}\right)^{rj}
       \left(\prod_{\ell=1}^j\gamma(c_\ell)^r\right)
       \mathcal H_j\!\left[F|_H\,\mathcal R_H
                                  \prod_{\ell=1}^j\mathcal D_b(c_\ell)\right].}
                                                                    \tag{5}
$$
For $r=0$ take every zeroth power to be one. In the restricted version include $1_{\kappa=j}$ **only in the numerator** on the left. At $N=2$ this is just fixed-sector domination. The proof for $r>0$ follows.

## 2. Rank-$r$ quotient and its volume

For a rank-$r$ D-flat pair, $QQ^\dagger=PP^\dagger$ since they miss a common direction. The two row frames and the positive spectrum are free data. Their common color plane can be adjusted by $SU(N)$, with the unused directions available to correct the determinant. Thus
$$
                 q\longmapsto M=P^\dagger Q
$$
identifies $\mathcal M_r$ smoothly with the rank-$r$ complex $f$ by $f$ matrices. For a local inverse take the positive polar factor on the row range and the partial isometry of $M$ to obtain $Q$ and $P$ in a fixed $r$-plane. No choice of ordered eigenvector frame is necessary.

In frames with just the first $r$ colors and flavors occupied in both matrices, the infinitesimal orbit $T_q$ is real of dimension $k$, orthogonal to $iT_q$. The off-diagonal generators between the two color spaces complexify to **all** variations in the lower two colors of those $r$ flavors in both chiral blocks. The remaining $r^2$ generators act inside the occupied rows. Thus
$$
        (T_q+iT_q)^\perp=N^0_q\oplus E',\qquad
        \dim_{\mathbb C} N^0_q=m,\quad\dim_{\mathbb C} E'=4b.       \tag{6}
$$
Here $E'$ is the last two colors of the last $b$ pairs. $H$ fixes $N^0_q$ and has no invariant vector on $E'$. The tangent to the rank-$r$ moment surface is precisely $T_q\oplus N^0_q$ as a real space. Indeed the derivative of the moment eliminates $iT_q$, the rank condition eliminates $E'$ by the lower-right minor test, and the dimension is $k+2m$ by the parametrization. This gives the metric on the quotient. In particular it is smooth through repeated nonzero singular values.

With $s_i>0$ the singular values of $M$, one has
$$
 \mathcal I_r(1)=
        \left(\frac{\pi}{2V}\right)^{m}
          \prod_{i=1}^r\frac{\Gamma(i)\Gamma(i+2b)}{\Gamma(i+b)^2}.
                                                                    \tag{7}
$$
The $s_i$ under this normalized measure are the eigenvalues of $ZZ^\dagger/(2V)$ for an $r$ by $(r+2b)$ matrix of independent standard complex Gaussians. Its two angular frames for $M$ are independently uniform with the usual simultaneous phase redundancy.

Here are details of the volume calculation. The derivative of $P^\dagger Q$ in holomorphic variables has range the tangent space of the rank manifold. The operator $FF^\dagger$ of [Mesons section 1](mesons.md) on that tangent has eigenvalues $s_i+s_j$ on the occupied square and $s_i$ on each of the two rectangular blocks with multiplicity $b$ there. Its adjoint has image in $N^0_q$ by the complex orbit and lower-row kernel. Thus the real volume divisor for $N^0_q$ is
$$
                \prod_{i,j\le r}(s_i+s_j)\prod_{i\le r}s_i^{2b}.
$$
For the image measure on the rank manifold take the two range planes in $\mathrm{Gr}_{\mathbb C}(r,f)$ with tangent norm the Frobenius norm of a $b$ by $r$ matrix, and a complex invertible square core. Varying each plane adds the corresponding rectangular block to the core derivative, with real Jacobian $\prod_i s_i^{2b}$ per plane. Frame derivatives in the square are triangular shears. Thus after the divisor one retains the ordinary square measure of Mesons and the extra $\prod_i s_i^{2b}$.

For clarity the volume of one plane space is $\pi^{rb}\prod_{i=1}^r\Gamma(i)/\Gamma(i+b)$. In graph coordinates $Z$ the tangent metric sends $dZ$ to $(1+ZZ^\dagger)^{-1/2}dZ(1+Z^\dagger Z)^{-1/2}$ by orthogonal projection. The volume density is $\det(1+Z^\dagger Z)^{-f}$ on the full-measure graph chart. Integrating the last row after multiplication by the inverse square root of $1+Z_{\rm earlier}^\dagger Z_{\rm earlier}$ decreases the exponent by one and supplies $\pi^r\Gamma(f-r)/\Gamma(f)$ at the first step by radial integration. Iteration gives the displayed volume. By [Mesons (2)–(4)](mesons.md), the square integral with that extra factor is $(\pi/(2V))^{r^2}\prod_{i=1}^r\Gamma(i+2b)/[(2V)^{2b}\Gamma(i)]$. This proves (7). The eigenvalue law follows either by the same singular Jacobian or by adding $2b$ columns to a square Gaussian in its Gram density. In particular there is no divergent integral over small nonzero singular values.

## 3. Finite residual fields

Put $s=t^{-1/2}$. Localize the **sector** integral by [Rank](sqcd_rank.md). On a compact surviving patch use a section with the common color range in the first $r$ rows. Choose separate special unitary flavor frames in which
$$
          Q=P=\begin{pmatrix}S^{1/2}&0\\0&0\end{pmatrix},\qquad
                         S>0
$$
at the representative $q$. This is possible since $b>0$ supplies space to correct each determinant. In particular in the rotated pair coordinates $q$ lies in the original real form. The frame choice is at each fixed modulus and can be smooth locally. For scalars we express the already chosen orthogonal coordinates in these frames. For the odd integral the two special unitary transformations on summed matter are exact by [Paired mass section 2](paired_mass.md). They commute with the gauge representation even for the fluctuating links. Their characters are one because each flavor action has determinant one in its multiplicity space. Scalar determinants are unchanged and any test $A$ is evaluated on the original representative.

Use site and link tubes as in [Principal BV (4)](principal_bv.md), now
$$
      \Phi_x=s q+U v_x+w_x+i E_q B_x/s,\quad v_0=0,\qquad
                  U_e^{\rm link}=\exp(X_e/s)h_e ,                   \tag{8}
$$
in site frames. $U$ is a complex isometry onto $N^0_q$, $w_x\in E'$ at **every** site, $E_q$ is a real orthonormal tangent frame, $X_e\in\mathfrak m$. The root projects onto the rank-$r$ moment surface, with normal $E'\oplus iT_q$. The other sites project onto $Gq$ with normal $N^0_q\oplus E'\oplus iT_q$. The frames have the local $H$ freedom acting also on $w$.

We record why bounded sets in (8) exhaust the estimate. The rank-$r$ patch in (6)–(8) of Rank has $C,F=O(1/s)$ and $J,Y=O(1/s^2)$ there in scaled units, after discarding uniformly small tails. Setting $C,F,J,Y$ to zero leaves a nearby rank-$r$ flat point at distance $O(1/s)$ in the scaled chart. Thus nearest projection leaves a bounded normal displacement in unscaled units. Bounded offsets in the tree frames do the same at other sites, with site cosets differing by $O(1/s)$ by the smooth tubes. Bounded chord displacements put all links within $O(1/s)$ of $H$ by the orbit immersion on the compact patch. The bounded moments control $B_x$ by their invertible derivative on $iT_q$ after the bounded normal displacements are known. Conversely bounded sets in (8) keep tree offsets, chord displacements and moments bounded. The $H$ links fix $q$ exactly. This gives an exhaustion by these coordinates, with slightly enlarged compact modulus patches and smooth cutoffs if needed. On the nonzero weighted support the index at the limiting $h$ agrees with the full one by continuity. Use zero extension at the boundary of the gauge weight.

The leading bonds are $X_e q+U(v_y-v_x)+h_e w_y-w_x$ with orthogonal pieces. The moment components are
$$
  \mu_{\mathfrak h}=\mu_H(w_x)+O(s^{-1}),\qquad
  \mu_{\mathfrak m}=2L_q^*E_q B_x+\mu_{\mathfrak m}(U v_x+w_x)
                                                   +O(s^{-1}).
$$
Thus a translate of each real $B_x$ integral removes the last quadratic shift. The soft term tends to $V\|q\|^2$. The neutral Gaussian has action $\sum_e\|v_y-v_x\|^2$, with the root fixed, and the charged scalar law is exactly the one in (3).

## 4. Odd integral and polarised mesons

Divide the broken summed gluino by $s$ and extract $s^{4kV}$ as in [Original chiral limit section 3](sqcd_pole.md). For the comparison matrix take links $h$, the broken Yukawa rows from $s q$ alone, and the $\mathfrak h$ rows from $w$ alone. The limiting divided skew matrix is unchanged by this comparison because $\mathfrak h$ kills $q,Uv$ and the finite offsets in the broken rows have the extra factor $1/s$. In the comparison matrix the heavy tangent is a real form and the remaining matter splits into fixed normal and charged normal. The $\mathfrak h$ Yukawa at $w$ sees only the latter.

The kernel argument in (5)–(6) of Original chiral limit uses only the nonfixed **tangent** copies. To verify it here choose $2rj$ negative complementary modes for the broken principal gluino in the off-diagonal colors and $2rj$ in the principal matter in the last two colors of the **first $r$ flavors**. At $h$ these are copies of the same real representation. They are orthogonal to the last $b$ flavors carrying $w$. Compensate the summed matter cross on the second set by the divided broken gluino, using the invertible $q$ pairing on this tangent. These vectors are in the zero-order kernel even with the full charged interaction at $w$. They have zero summed matter and zero unbroken gluino. The varying Yukawa entries therefore vanish between them. The first link variations of $C D$ vanish between them by the differentiated circle identity at $D=1$ in one chirality. Each broken bilinear in the insertion has two divisions. Consequently the top coefficient up through order $s^{-2rj}$ is exactly that of the comparison form with all gluino insertions projected to $\mathfrak h$. Indeed filling $4rj$ kernel slots at this order requires $2rj$ first variations entirely between those vectors. This argument permits extra kernels in both charged and heavy blocks.

The comparison now factors. With $D_q=\sqrt{\det L_q^*L_q}$, on compact parts of (8) at index $j$ the odd limit is
$$
 \lim_{s\to\infty}s^{2rj-4kV} I_{U,\Phi}(\mathcal R)=
   [y^{4k}D_q^4]^V p_0^{m}
      \left(\frac2{y^2}\right)^{rj}(\det S)^{-j}
                       T_{r,j}(h)\,I_{h,w}^{H,b}(\mathcal R_H).    \tag{9}
$$
For this evaluation use [Paired mass (2)](paired_mass.md) on the heavy real tangent. On the moving copies the mass eigenvalues are $s y\sqrt{s_i/2}$. The fixed broken directions are free in color with AP signs. This gives (9) by the same deletion calculation as (8) of Original chiral limit. There is no phase in these frames. The equality is for undivided integrals including all odd partners. The Taylor bounds use bounded derivatives of the gapped matrices on compact patches and no inverse of the charged spin integral.

Each $s^{-2r}\mathcal D(c)$ has a finite polynomial limit. Divide the first $r$ flavor rows and columns of the meson sum by $s$, one division each. In the limit the result is holomorphic in the neutral coordinates $v_x$ at fixed $w$, since $U$ is complex linear in $(Q,\widetilde Q)$ coordinates. Formula (9) and the translated $B$ integrals are independent of $v$. Thus in the entire product of these determinants one can put $v=0$ after integrating the neutral Gaussian, by its common circular symmetry. The limiting matrix at $v=0$ is block diagonal with entries $\gamma(c) S$ and $\sum_x c_x\widetilde w_x w_x$, where the latter uses the residual pair notation. The resulting product contributes precisely
$$
        (\det S)^j \prod_{\ell=1}^j
                         \gamma(c_\ell)^r\mathcal D_b(c_\ell).
$$
In particular this prescription works also for $\gamma(c)=0$. It cancels the denominator of (9) everywhere on a surviving patch.

## 5. Normalization and scope

The site Jacobian at the root is $s^{2m}D_q c_G$ times the quotient volume, charged Lebesgue volume and $dB_0$ in probability site frames. Indeed in addition to the $2m$ horizontal coordinates scaled by $s$ there are $k$ orbit coordinates scaled by $s$ and $k$ normal coordinates divided by $s$, with the remaining real $2n'$ unscaled. At each other site it is $D_q c_G$ times the neutral and charged scalar and real $B$ volumes. Each link gives $s^{-k} c_G^{-1}dX\,dh$. These are the determinants of [Principal BV section 4](principal_bv.md) with the additional orthogonal space in (6). The $B$ and $X$ integrals contribute $(\sqrt{2\pi}/(2g))^k/D_q$ and $\pi^{k/2}/D_q$ per site and per link respectively. The rooted neutral Gaussian contributes $\pi^{m(V-1)}\tau_\Lambda^{-m}$. The scalar normalization splits because $2Nf=k+m+n'$. The factors of $D_q$ cancel against (9), and $s^{4kV}$ cancels the link divisions. What remains is $s^{2m}$ times the right side of (5) without $C_{\rm vac}^{-1}$. Exhaustion and removal of all scalar and orbit cutoffs are justified by Rank sections 2–3. For the limiting polynomial formulas the charged fields have the uniform Gaussian estimate of (3), and neutral and modulus integrals are finite by the rooted covariance and (7). This also justifies translating the full $B$ integrals and using circular symmetry after localizing the proof. Divide by $Z(t)\sim C_{\rm vac}t^{-m_{\rm vac}}$ to obtain (5).

For $f=N-1$ the simplest word has $j$ meson determinants and $j$ positive gluino bilinears. Its order-$t$ coefficient is a one-pair $SU(2)$ integral with the reduced determinant (2). For $f=N$ there are no required gluino bilinears. A single-site determinant equals the product of a baryon and an antibaryon in the two chiral blocks. Its order-$t^5$ coefficient uses two pairs. At higher flavors the chirality of the gluino insertions reverses. These are finite-spacing statements about this regulator. They neither establish a quantum relation on continuum moduli nor allow exchanging the mass and thermodynamic limits.

[Algebra checks](check_sqcd_two.py) test the charged coefficient with nonzero interactions, the rectangular volume and the neutral averaging.
