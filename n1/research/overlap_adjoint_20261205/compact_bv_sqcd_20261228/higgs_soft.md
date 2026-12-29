# A simultaneous soft limit with a prescribed residual gauge theory

Take [Reduction](higgs_reduction.md) at fixed box and fixed couplings, $\mathcal W=0$, and allow an arbitrary real $w\ne0$, including nonprincipal orbits. Now remove the soft mass **at the same time** as the orbit tends to infinity. The estimates below do not require sending the orbit radius to infinity at fixed mass first. One can make the additional scalar force vanish uniformly, with the original action derivatives on a growing ball of field space. We specify the changes of regulator since this order of limits is sensitive to the large-field prescription.

## 1. Result

Use $W,G,H,\mathfrak m,T,W',k,n,L,C_{G,H}$ from [Reduction (1)–(4)](higgs_reduction.md). Put
$$
   s=t^{-1/2}\ge1,\quad R=M s,\quad M\to\infty,\quad
   k'=\max_{u\in W'}\dim\mathfrak h u,\qquad m=n-k-k'.
$$
The exponent $m$ also equals $n-\max_{v\in W}\dim\mathfrak g v$ by the real slice at $w$, or the rank argument of [Small mass section 2](higgs_limit.md#2-the-moment-estimate-including-singular-strata). Use the onsite pin $tR^2 F(\phi/R)$ of Reduction with $F=1+\|\,\cdot\,\|^2$ outside a tube disjoint from zero. Keep the full moment and hopping. There are two versions of the vertex. In (1) below write $\mathscr M$ for the symmetric mass matrix called $M$ in Reduction, and use the same function $f$ as there.
$$
\begin{array}{c|c|c}
 &B\text{ in the bare Yukawa}&
                A(h)\text{ multiplying the residual density}\\ \hline
 \text{separated scales}&f(\mathscr M^\dagger\mathscr M/(sR))&1\\
 \text{original}&I&\widetilde p_{\mathfrak m}(h)^2
\end{array}                                                         \tag{1}
$$
Use the chiral pair $P_+B+P_-\overline B$ as in Reduction. The residual theory has the original vertex, scalar field $u\in W'_{\mathbb C}$, soft mass $t$ and gauge group $H$, with the same restricted gauge weight in both cases. Its undivided density is $\rho_{H,t}$. Write $\mathcal P_R$ for the light marginal in the frames of Reduction with the factor $C_{G,H}^{-V}$, using cutoffs equal to one on smaller tubes. Write $\rho_{R,t}$ for the full density, including cutoffs when $\mathcal P_R$ is used.

**Estimate.** For either row of (1), uniformly in $s\ge1$ for sufficiently large $M$,
$$
 t^m\big\|\mathcal P_R\rho_{R,t}-A(h)\rho_{H,t}\big\|_{j}
                                  \ \le\ C_j M^{-1}.                \tag{2}
$$
The norm integrates the absolute values of the coefficients of the **physical** light exterior polynomial, keeping principal and algebraic spinors separately. It permits every fixed polynomial weight of degree $j$ in the norms of
$$
                 u_x/s,\quad h_eu_y-u_x,\quad\mu_H(u_x).            \tag{3}
$$
This is an estimate on the full changing residual measure, before taking any distributional limit of that measure. The discarded original integral with bounded spinor rows is smaller than any power of $M^{-1}$ in the same scaled units, also with polynomial weights in $\phi/R$, the original covariant differences and moments. The corresponding undivided scalar formulas, including the absolute Pfaffian **before** fiber integration, are
$$
 \begin{split}
  t^m C_{G,H}^{-V} Z_{R,t}
        &= t^m Z_{H,t}[A]+O(M^{-1}),\\
  t^m C_{G,H}^{-V} Z_{R,t,\rm abs}
        &= t^m Z_{H,t,\rm abs}[A]+O(M^{-1}).
 \end{split}                                                       \tag{4}
$$

In particular for any joint limit $s\to\infty$, $M\to\infty$, the right sides tend to the **same strictly positive number** given by [Principal orbits (4)](principal_orbits.md) on the residual theory with the test $A$. The normalized light integrals have the corresponding limit when the residual tests have a limit under that theorem or the ordered-word rule of Small mass. The normalized link law has a simple description. Let $K\subset H$ be the principal stabilizer of $H$ on $W'$, and $\mathfrak m'=\mathfrak h\ominus\mathfrak k$. The law is the pure $K$ integral times
$$
                \widetilde p_{\mathfrak m'}^2\, A|_K                 \tag{5}
$$
with its own normalization. All factors in (5) are nonnegative on the restricted support and positive near identity. By real slices $K$ is also a principal stabilizer of $G$ on $W$: take a small generic $w+u$ with $u\in W'$ and use the slice rank and the open principal orbit type there. For the original vertex the orthogonal direct sum $\mathfrak m\oplus\mathfrak m'$ thus recovers the **same gauge law as without the pin**, with the scalar directions now centered about a chosen orbit. The first row of (1) removes the first broken factor even for nonprincipal $w$. If $H$ fixes $W'$ the result is pure $H$ with free neutral matter. Neither the absolute statement nor the convergence of normalized observables in this simultaneous limit requires an assumed nonvanishing denominator at general finite mass.

One can choose, for example, $R=s^{3/2}$. After subtracting the field-independent $tR^2$ per site, the pin agrees with $t\|\phi\|^2$ on $\|\phi\|\le cR$. Its **additional** first derivative has global supremum $O(tR)$, which then tends to zero. All derivatives of order $l\ge1$ have corresponding difference bounds $O_l(tR^{2-l})$ since the change of shape is compactly supported in $\phi/R$. The modified vertex agrees with the original one on $\|\phi\|\le c'\sqrt{sR}$ including derivatives in the interior. The subtraction just described multiplies $Z_{R,t}$ in (4) by $\exp(VtR^2)$ and leaves normalized tests unchanged. A force small in supremum can still change the large-field law. These assertions are in lattice units at fixed coupling and fixed volume.

## 2. A site Jacobian with no large-field loss

Use normal frames and set
$$
  \Phi=Rw+u+i c,\quad c\in T,\qquad
  J(u)X=R L X+\operatorname{pr}_T(X\operatorname{Re}u),\quad
  D=\mu_{\mathfrak m}(\Phi).
$$
In a fixed small relative tube $J$ has inverse bounded by $C/R$. The following identities are exact:
$$
 \mu_{\mathfrak h}(\Phi)=\mu_H(u),\qquad
 D=\mu_{\mathfrak m}(u)+2J(u)^*c,\qquad
 c=c_0(u)+\tfrac12(J(u)^*)^{-1}D,\quad
 c_0(u)=-\tfrac12(J(u)^*)^{-1}\mu_{\mathfrak m}(u).                  \tag{6}
$$
Indeed $\mu_X(a+ib)=2\langle Xa,b\rangle$ for real $a,b$. Use $Xw\in T$ and orthogonality to $\operatorname{Im}u$, and $H$-invariance of $T,W'$. In the site chart the only missing real components of the normal coordinates are those of $\operatorname{Re}\Phi$ along $T$. The orbit derivatives on those components give exactly $|\det J(u)|$. The $dc$ to $dD$ Jacobian cancels this determinant, leaving the site volume
$$
        \frac{\operatorname{vol}G}{2^k\pi^n\operatorname{vol}H}\,
                               du\,dD                               \tag{7}
$$
times the probability frame measure. In particular there is no power of $u$ in this factor. For $U=\exp(X/R)h$ use the link Jacobian of Reduction.

We will use the following bounds, with constants on the relative tube:
$$
 \begin{split}
 |c_0(u)|&\le C|u|^2/R,\qquad
               \|d c_0(u)\|\le C|u|/R,\\
 |A c|&\le C(|u|\,|A u|+|A|\,|D|)/R,\qquad A\in\mathfrak h,\\
 |h c_y-c_x|&\le C\big[(|u_x|+|u_y|)|h u_y-u_x|+|D_y|+|D_x|\big]/R .
 \end{split}                                                       \tag{8}
$$
The first line follows by differentiating (6). The second uses equivariance, $A c_0(u)=d c_0(u)[Au]$, and the last uses the mean value theorem on a slightly larger normal ball. Both hold when $u$ is as large as order $s$. Simply bounding $c$ by $C(|u|^2+|D|)/R$ in an unscaled hopping or Yukawa row would lose a power of $s$.

## 3. Uniform integration estimates

Use small fixed relative site and link tubes as in Reduction, the sites sufficiently narrow compared with the link tube. For the real part of the bond difference the leading two terms are $L X$ and $\operatorname{Re}(h u_y-u_x)$ in orthogonal subspaces. The error is bounded by $C |X|(|X|+|u_y|)/R$, absorbed by choosing the tubes small. In the imaginary part project onto $W'$ to kill $h c_y-c_x$. The extra term there is bounded by $C |X|(|u_y|+|c_y|)/R$. Thus the positive scalar action controls a constant times
$$
 \sum_e (|X_e|^2+|h_e u_y-u_x|^2)
       +\sum_x\big(|u_x/s|^2+|\mu_H(u_x)|^2+|D_x|^2\big).             \tag{9}
$$
The constants may depend on the fixed couplings and lattice. In the tubes the pin is $s^{-2}(|u|^2+|c|^2)$. By (8), its difference from $|u/s|^2$ and the difference between the bond energy and $|LX|^2+|h u_y-u_x|^2$ are bounded by $C/M$ times a fixed polynomial in the quantities of (9). For example $|c|/s\le C M^{-1}(|u/s|^2+|D|)$, and the hopping remainder uses $h c_y-c_x$ itself only in the last line of (8). The two moment energies are already exact. For exponential differences use $|e^{-a}-e^{-b}|\le |a-b|(e^{-a}+e^{-b})$ with real $a,b$. Both exponents retain (9).

To handle the odd part work first in $(L_B,\chi)$, writing $\eta=L_B-B_\Gamma\chi$. For the $4kV$ broken gluino coordinates of $L_B$ divide by $R$ as in Reduction. Their Jacobian cancels the powers of $R$ on the links. In the residual variables transport by an $H$ tree and write $v=u_0$, $u_x=v+\delta_x$. The $H$ tree is used for estimates only. Rotate the unbroken gluino to the real singular basis of $A\mapsto Av$ and divide each of its four summed components by $1+\sigma_i(v)$ at each site. This supplies
$$
                        B_H(v)^{4V}
       =\left(\prod_{i=1}^{\dim H}(1+\sigma_i(v))\right)^{4V}.       \tag{10}
$$
Every divided Yukawa row along $\mathfrak m$ is bounded by a fixed constant in the tube and differs from its $w$ row by at most $C M^{-1}$ times a polynomial in (9). Along a unit singular vector $A$ of $\mathfrak h$, the $W'$ row is the residual row, of divided size at most $C(1+|\delta_x|)$. The tangent error is bounded by $C|A c|/(1+\sigma_i(v))$, which by (8) has the required $M^{-1}$ bound since $|A u_x|\le \sigma_i(v)+C|\delta_x|$. This comparison uses real singular directions and holds in both chiralities. In particular it does not assume a lower bound on a nonzero complex singular value of the residual row.

For either row of (1) all other entries stay bounded, and one can insert bounded rows of principal and algebraic fields. The rotated and divided rows have not grown. The absolute estimate is now (10) times fixed polynomials in (9), with the Gaussian from (9). The offsets $\delta$ are controlled by tree differences. Integrate out $X,D$ at this bound and use [Small mass (6)–(7)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers) for $H,W'$ with reduced positive constants. The $l$ chords and $V-1$ offsets remove exactly $4V$ powers of $B_H$. The root integral scaled by $t^m$ is bounded by the moment estimate there, with arbitrary fixed polynomial weights as in (3). A fixed fraction of (9) can be kept in reserve throughout.

For completeness the original integral **outside** the tubes has the requisite uniform decay even without a power relation between $s$ and $M$. Apply the tree bound of Small mass to $G,W$ before changing frames. Its proof applies to both contractions $B$ in (1) by using $(L_B,\chi)$ and retaining a fraction of the kinetic and moment energy. Instead of the old root Gaussian keep
$$
          \exp(-c\,{\rm dist}(v_{\rm full}/s,M Gw)^2).
$$
If any site is outside the smaller tube its own pin pays $c'M^2$ in addition, by dividing the pin budget. When every site is in that tube but some link is outside the smaller link tube, the bond costs at least $c'' R^2$ by compactness and the stabilizer definition. The scaled remaining root integral grows at most polynomially in $M$. Indeed in $v_{\rm full}=s z$ it has the measure $s^{2(k+k')}e^{-c s^4|\mu(z)|^2}d^{2n}z$. Its mass on a ball of radius $r\ge1$ is at most $C r^{2m}$ by homogeneity and the unit-ball estimate at parameter $s^2r^2$ in Small mass (4). Use a ball of radius $2M\|w\|+2$ and the Gaussian beyond. This proves rapid decay in $M$, with the polynomial weights stated after (3). In particular a rough polynomial in $R$ multiplying $e^{-cM^2}$ is unnecessary.

## 4. Comparison of densities

On (9) restricted to each displayed norm at most $M^{1/4}$, the first filter of (1) is exactly the spectral projector onto the small cluster of $\mathscr M^\dagger\mathscr M/R^2$. Indeed
$$
 \|\mathscr M(\Phi)/R-\mathscr M(w)\|
       \le C\big[|u|/R+(|u|^2+|D|)/R^2\big].
$$
The large singular values are bounded below and the small ones are $O(M^{-3/4})$. Multiplying their squares by $M$ selects precisely the desired cluster for large $M$. If $k=0$ it is the full space. Therefore the projector differs from $\operatorname{pr}_{\mathfrak h\oplus W'}$ by $O(M^{-1})$ times a fixed polynomial in (9). This follows by the separated contour, including degenerate singular values inside either cluster. The complement of the restriction already has rapid tails by (9)–(10).

The free spin matrices multiplied by their supported gauge weight are smooth on the compact link space in the sense of weighted coefficients, by [Regulator (2)–(3)](regulator.md). A straight interpolation of links need not stay inside the support. Use the weighted zero extension on each coefficient. The resulting change at $\exp(X/R)h$ instead of $h$ costs $C|X|/R$. The same estimate holds on the link Jacobians. With the two divisions in section 3, each difference of entries in both the spin action and physical insertion rows is thus $O(M^{-1})$ with the previous polynomial losses. The divided light principal slot, for example, is its divided summed slot minus its row of $B_\Gamma\chi$, with only the latter term changed by the projector. Expansion of a finite exterior polynomial now gives the difference bound after integration with (9)–(10). This argument compares coefficients in the physical light odd coordinates by testing with complementary monomials. A field-dependent odd scaling is used only to estimate those integrals.

In the comparison expression the scalar exponent is the sum of the two independent Gaussian exponents $|LX|^2,g^2|D|^2/2$ and the residual scalar exponent. It can be integrated on the whole product space. To see that its own tube tails are negligible, impose again the bound $M^{1/4}$ on each norm in (9). Then $|u|/R,|c|/R,|X|/R$ are all small by (6), so this set is contained in the smaller tubes. The rest is estimated by (9)–(10) on the comparison side. Undo the residual congruence for evaluation. The broken odd slots saturate exactly as in [Reduction (9)–(11)](higgs_reduction.md). Both real representations of a broken direction are exhausted, giving the respective factor $A(h)$ and the constant $|y_+|^{4kV} d_w^{4V}$. The heavy polynomial retained before extraction is independent of all light insertions. Combine (7) with the $D,X$ integrals and the link densities to obtain exactly $C_{G,H}^V$, since $d_w^{4V}$ cancels the determinants of the four link Gaussians per site. This proves (2). For the empty spin test the leading coefficient at each bosonic point is the product of the broken constant, $A(h)$, the light Pfaffian and positive real factors. Apply $\big||a|-|b|\big|\le |a-b|$ there, **before** the integrations, to prove the second assertion in (4).

## 5. Scope of the comparison

This gives a simultaneous theorem in the two infrared parameters at every fixed lattice, including the sign, the normalization, ordered spin words and the residual gauge measure. No bound uniform in the lattice size, spacing or bare coupling is asserted. For a principal real orbit, the unbroken Lie algebra and all components of the stabilizer fix the normal matter space. Then $\mu_H=0$ on that normal module, and one may pass directly to the multiplicative pure-gauge and neutral Gaussian factors with (2). For nonprincipal orbits the **entire charged** residual integral at the actual mass is compared in (2). Its own further small-mass behavior, including (5), differs from keeping that mass fixed.

See [the source estimate](higgs_soft_bv.md) for the distinction between ordinary and distributional Ward comparisons, and [the replay](check_higgs_soft.py) for the Jacobian and charged-row bounds.
