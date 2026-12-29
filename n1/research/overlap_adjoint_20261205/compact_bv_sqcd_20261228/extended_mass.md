# Unpinned two- and six-scalar adjoint theories at small mass

For the actual extended candidates, the large squarks need no externally selected direction. We compute the full vacuum asymptotic and the leading scaled law. With the $\mathcal N=4$ commutator superpotential the exponent is **three times the rank** even at nonzero coupling. The coefficient contains a determinant in the original action. The proof includes the enhanced gauge stabilizers, and positivity is after the original oriented odd integral. We take the soft mass to zero first, at each sufficiently specified finite box. The result is not an interacting continuum construction at the scalar origin.

## 1. Action and limit

Use [Regulator (1)–(8)](regulator.md) and the representations and invariant metric of [Scalar tails](extended_tails.md). Take $p=2$ real scalar columns with one adjoint chiral and zero superpotential, or $p=6$ with three adjoints and
$$
           \mathcal W=i\sqrt2\,g\,\langle\phi_1,[\phi_2,\phi_3]\rangle .
$$
Use $g>0$, $y_\pm=g/\sqrt2$, the same metric for all adjoints, a common positive soft mass squared $t$, no pin, and all four AP spin cuts. Write $\phi_j=(v_{2j-1}+i v_{2j})/\sqrt2$. The positive scalar cost is exactly (4) of Scalar tails by [Classical (2)–(3)](extended_classical.md). Its measure is $\prod_{x,i}d v_{x,i}/(2\pi)^{pdV/2}$ in total, where $d=\dim G$ and there are $V$ sites. Use the original lattice spinors $\eta$ and their algebraic partners $\chi$, and set
$$
             h=(p+2)/2\quad\text{(number of adjoint Majoranas)} .
$$
Use the same sign-kernel action for each. Besides the original $L=\eta+\chi$ we give the answer for one explicitly changed vertex, denoted by subscript B. Only inside **both** the gauge Yukawa and superpotential Hessian use
$$
 \begin{split}
       L&=\eta+B(v)\chi,\\
       B(v)&=f(\|v\|^2/b^2) I+
           (1-f(\|v\|^2/b^2))
                    \left(I-\sum_i\operatorname{ad}(v_i)^2\right)^{-1}.
 \end{split}                                                       \tag{1}
$$
Here $f$ is smooth, between zero and one, one on $[0,1]$ and zero above two. Use fixed $b\ge1$ or $1\le b=o(t^{-1/2})$. This positive contraction is site-local, smooth, covariant, and has at most polynomial growth of each prescribed derivative for fixed $b$. The inverse is of a positive color matrix bounded below by the identity. No spin inverse occurs. The original choice will be indicated by subscript O.

Let $r=\operatorname{rank}G^0$, $k=d-r$, $H=Z_G(T)$ and $\mathcal W_G=N_G(T)/H$ as in Scalar tails. Here $T$ denotes the maximal torus, distinct from the spin row $T_A$. The notation $\mathcal W_G$ in this note refers to the finite group, and $\mathcal W_g(U)$ to the actual plaquette density. Use the Haar **probability** measure on every link, and metric volumes for $G,H$. Let $\tau_\Lambda$ be the tree cofactor of the scalar graph Laplacian as in [Small mass (2)](higgs_limit.md). In the original orientation put
$$
        p_0=\operatorname{Pf}(CD_{\mathbf1}(1)),\qquad
        \widetilde p_{\mathfrak m}(U)
                     =\operatorname{Pf}\!\left(C(1-D_{\mathfrak m}(U))\right)
$$
for the trivial single real color and the real $H$-representation on $\mathfrak m=\mathfrak t^\perp$. Define
$$
 \begin{aligned}
  \mathcal J_{\rm O}
     &=\int_{H^{4V}}\!dU\,\mathcal W_g(U)
                                   \widetilde p_{\mathfrak m}(U)^h,&
  \mathcal J_{\rm B}
     &=\int_{H^{4V}}\!dU\,\mathcal W_g(U),\\
  C_p&=
    \left[\frac{(2\pi)^{3/2}g^3}{2^{p+2}}\right]^{kV}
    \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^{3V}
       \frac{p_0^{hr}}{|\mathcal W_G|(V\tau_\Lambda)^{pr/2}} .
 \end{aligned}                                                     \tag{2}
$$
The collar in each integral is the restriction of the original weight. Keep its normalization. For either indicated choice, when $d>0$,
$$
        \boxed{\displaystyle
           \lim_{t\downarrow0} t^{pr/2} Z_\bullet(t)
             =\lim_{t\downarrow0}t^{pr/2}Z_{\bullet,\rm abs}(t)
             = C_p\mathcal J_\bullet>0 .}                          \tag{3}
$$
Take the absolute value of the complete Pfaffian at each link and scalar configuration for the second quantity. Thus the signed vacuum is nonzero for sufficiently small $t>0$. The normalized ratio of that vacuum to the absolute one tends to one. In the original signed vacuum the error in the scaled expression is $O(t^\delta)$ for some $\delta>0$ by [Small-mass expansions](soft_expansion.md). A filter with $b$ depending on $t$ is outside that rate statement.

On gauge and Weyl invariant observables the limiting scaled scalar and gauge laws are independent. The scalar tuple is a centered Gaussian on $\mathfrak t^p$ of covariance $I/V$, modulo the **same** $\mathcal W_G$ on all entries. The gauge links have the corresponding normalized distribution in (2) on $H$. In particular
$$
        \frac t2\sum_{x,i}\|v_{x,i}\|^2\ \Longrightarrow\
                                  \operatorname{Gamma}(pr/2,1).
                                                                    \tag{4}
$$
The result also includes joint covariant measurements through section 4. For $d=0$ the theory has no adjoint fields. Then $H=G$, $\mathcal W_G=1$, (2)–(3) give the finite gauge sum and the quantity in (4) is zero.

## 2. Tubes around a commuting tuple

By [Scalar tails sections 2–3](extended_tails.md), after multiplying by $t^{pr/2}$ we can exhaust the absolute integral by compact patches approaching regular commuting tuples, with bounded offsets, chord displacements and site brackets. We now compute there. Write $s=t^{-1/2}$, $q\in\mathfrak t^p$ with stabilizer exactly $H$ and no zero root vector. Let
$$
     L_q X=([X,q_i])_i,\qquad
     N_q=\mathfrak m^p\ominus L_q\mathfrak m,\qquad
     D_q=\sqrt{\det_{\mathfrak m}(L_q^*L_q)}
                        =\prod_{\alpha\ \rm root}\rho_\alpha(q).
$$
The adjoint notation here is for real Euclidean coordinates. The dimension of $N_q$ is $(p-1)k$. In the root planes the differential $J'_q$ has kernel exactly $\mathfrak t^p\oplus L_q\mathfrak m$ and Jacobian $D_q^{p-1}$ on $N_q$, by the singular values in (5) of Scalar tails.

Use independent site frames $g_x\in G/H$ with local lifts. Set
$$
 \begin{split}
       v_x&=\operatorname{Ad}(g_x)
                    (s q+u_x+b_x/s),
      & u_x&\in\mathfrak t^p,\quad u_0=0,\quad b_x\in N_q,\\
       U_e&=g_x\exp(X_e/s)\,h_e\,g_y^{-1},
      & X_e&\in\mathfrak m,\quad h_e\in H.                           \tag{5}
 \end{split}
$$
The distinguished root is $0$. This time the site frames are used on **all** links. In a chart the root projection is to the commuting submanifold, with Cartan coordinates specified up to a common $\mathcal W_G$. Smoothness here follows directly by choosing one regular combination as in Scalar tails and placing it in a torus slice. The other commuting entries must then be in that same Cartan. At the remaining sites use the normal chart to the orbit of $q$ alone. Its normal is $\mathfrak t^p\oplus N_q$. This gives unique normal coordinates for sufficiently small scaled displacement on compact regular patches. A second choice of the representative of $q$ changes all frames together. The division by $|\mathcal W_G|$ occurs once.

Here are details on exhausting the scaled charts. At the root the bracket differential is bounded below on the normal of the commuting submanifold. The scaled bracket $s^{-2}J(v_0)$ thus implies a normal displacement $O(s^{-2})$ in scaled units, by Taylor's theorem in its normal tube. For another site use the tree-gauge bound first. In the transported frames its scaled distance from that root is $O(1/s)$, so its closest orbit patch lies within $O(1/s)$ of the common one. The unscaled Cartan displacement and $b_x/s$ are bounded. The bounded bracket, after removing the quadratic in these bounded displacements, then controls $J'_q b_x$, hence $b_x$. The link kinetic terms bound $\|\operatorname{Ad}(g_x^{-1}U_e g_y)q-q\|$ by $C/s$. On a compact regular set this forces the link into the tube of $H$ and controls the coordinates $X_e$ in (5) by the positive least singular value of $L_q$. Tree transport and the finitely many chords control all kinetic terms on the bounded sets. Conversely bounded normal coordinates in (5) have those bounds. The tightness in Scalar tails therefore permits ordinary compact-patch limits followed by exhaustion.

Use uniform probability for site frames and for $h_e$, Lebesgue measure on all the linear coordinates. For the scalar and link volume before the constant scalar normalization, (5) contributes, up to a factor tending uniformly to one,
$$
       \frac{1}{|\mathcal W_G|}
       s^{pr-(p+2)kV} D_q^V
              \left(\frac{\operatorname{vol}H}
                               {\operatorname{vol}G}\right)^{3V}.  \tag{6}
$$
Indeed the root $q$ contributes $s^{pr}$. Each site contributes $s^k D_q$ from the orbit and $s^{-(p-1)k}$ from the normal. The frame volume at each site is $\operatorname{vol}G/\operatorname{vol}H$. Each link contributes $s^{-k}\operatorname{vol}H/\operatorname{vol}G$. The shared coordinates affect subsequent blocks triangularly. Local lift changes preserve all these volumes.

The limits of the positive energies are
$$
       \tfrac V2\|q\|^2,\qquad
       \tfrac12\sum_e\big(\|L_q X_e\|^2+\|u_y-u_x\|^2\big),\qquad
       \tfrac{g^2}2\sum_x\|J'_q b_x\|^2.                            \tag{7}
$$
Indeed $H$ fixes $\mathfrak t$ pointwise and the two kinetic parts are orthogonal. The Cartan entries of $u_x$ commute with one another and $q$. Thus the normal integrals of the links and site brackets give respectively
$$
          (2\pi)^{2kV}D_q^{-4V},\qquad
          (2\pi)^{(p-1)kV/2}g^{-(p-1)kV}D_q^{-(p-1)V}.              \tag{8}
$$
The $u$ integral gives $(2\pi)^{pr(V-1)/2}\tau_\Lambda^{-pr/2}$ and the integral in $q$ gives $(2\pi/V)^{pr/2}$. We still need the spinor contribution before making these integrations.

## 3. Saturation, orientation and constants

Rotate the odd fields into the site frames. Orthogonal color changes on a full spin packet have determinant one. Write $L,\chi$ for the independent integration variables so $\eta=L-B\chi$, with $B=I$ for the original action. In canonical spin units $\Psi=\eta/\sqrt2$ the internal fermion term is the one of [Classical (1)–(2)](extended_classical.md). Hence the actual bare skew matrix in **unscaled** $L$ variables contributed by the full vertex at a site is
$$
             \frac g2\sum_I \sigma^I \operatorname{ad}X_I(v),
                                                                    \tag{9}
$$
with $X^{0i}=(v_{2i-1}+i v_{2i})/2$ and their dual conjugates in the notation of [Clifford (1)](extended_clifford.md). Restrict to the first pair of flavors for $p=2$, using just the two corresponding internal directions. This coefficient uses the Hessian factor $1/4$ in the exponent of Regulator (8). No independent mass constant has been introduced.

Multiply every $L$ coordinate on $\mathfrak m$ by $s^{-1/2}$ by congruence. The Pfaffian undoes this with $s^{(p+2)kV}$. The rescaled heavy rows now pair **only** among themselves, by (9) at $q$. Indeed the leading matrix has zero Cartan rows and columns. The bounded scalar offsets touching any rescaled row disappear. No matrix of the form (9) has a Cartan-to-Cartan entry by invariance. Kinetic and partner entries involving any rescaled row tend to zero as well.

For an opposite root pair let $a=(\alpha(q_i))_i$ and let $S_p(a)$ be the $4h$ by $4h$ spin matrix in (9) with the color adjoints replaced by the corresponding real root frequencies and the factor $g/2$ omitted. The plane contributes the skew matrix consisting of the two by two real complex structure tensored with $(g/2)S_p(a)$. In the given orientation
$$
         \operatorname{Pf}_{\rm pair}
                  =(g/2)^{4h}\det S_p(a)
                  =(g/2)^{4h}\|a\|^{4h}.                           \tag{10}
$$
Here the ordered plane colors can be placed first because the constituent packets have four components. The off-diagonal-block Pfaffian sign is $(-1)^{4h(4h-1)/2}=1$, and reversing the plane also has sign one. To check the determinant, $S_p$ is linear in $a$ and $S_p\widetilde S_p=(\sum_i a_i^2)I$ by the internal Clifford relation, since the inverse metric there is $2*$. In six variables this irreducible quadratic and degree $4h$ force $\det S_p$ to be a constant times $(\sum_i a_i^2)^{2h}$. At $a=(1,0,\ldots,0)$ the only flavor pairs are $01,23$, with off-diagonal spin blocks $-iC P_++i C P_-$ up to sign. Each determinant is one. In two variables the single $01$ block has the two conjugate scalar factors times those chiral blocks. Its determinant is $(a_1^2+a_2^2)^2$, and the two-flavor matrix has its square. This also gives (10) with $h=2$.

Consequently the surviving heavy factor is
$$
                         (g/2)^{(p+2)kV}D_q^{(p+2)V}.               \tag{11}
$$
At the residual links the spin matrices split into $\mathfrak t,\mathfrak m$ blocks by $H$ covariance. In the original choice the remaining heavy principal spinors are $\eta_{\mathfrak m}=-\chi_{\mathfrak m}$. Their exponent is $\chi_{\mathfrak m}^T C(D_{\mathfrak m}-1)\chi_{\mathfrak m}/2$ per species. It gives $\widetilde p_{\mathfrak m}$ since $(-1)^{2kV}=1$. For (1), $B$ tends to projection onto $\mathfrak t$. To see this put $D_v=-\sum_i\operatorname{ad}(v_i)^2\ge0$. On $\mathfrak t$ its quadratic form is $O(s^{-2})$ by (5), and $0\le I-(I+D_v)^{-1}\le D_v$. The large eigenvalues of $s^{-2}D_v$ converge on the positive subspace of $D_q^{\rm op}=-\sum_i\operatorname{ad}(q_i)^2$, separated from zero. This proves the projection limit, also uniformly on compact patches. The cutoff in (1) tends to zero there. Thus $\eta_{\mathfrak m}=0$ in surviving tests and the free algebraic $\chi_{\mathfrak m}$ has normalized integral one. Both choices have the original massless Cartan spinors and algebraic partners, giving $p_0^{hr}$. The Cartan gauge transport is trivial even for a disconnected $H$.

Combine (6), (8) and (11). The exponent of $D_q$ per site is $1-4-(p-1)+(p+2)=0$. The exponent of $g$ per broken color and site is $p+2-(p-1)=3$. The scalar normalization leaves the power $(2\pi)^{3kV/2}$ after the elementary integrations. This gives exactly (2). For $p=2$ the constant agrees with [Small mass (2)](higgs_limit.md) in the single-adjoint case, including the metric volume of $G/H$ and the one common Weyl division.

All pointwise vacuum limits are nonnegative by [Regulator (4)](regulator.md) applied also to $1-D$ by reversal of the polar sign, or by continuity from its massive contraction. For that reversal the mass-one orientation is unchanged and the interpolating singular values have the same lower bound. Both $p_0$ and the free complement are strictly positive on the even AP box. A neighborhood of the identity in $H$ has positive Haar mass and positive restricted plaquette weight. Thus the full constant is strictly positive. Applying the absolute tightness of Scalar tails to the original spin integral and to its absolute value proves (3), without separating the phase of a vanishing configuration. The same calculation gives (4).

## 4. More source coordinates

For a fixed polynomial in $\sqrt t\,v_x$, original principal and algebraic spinors, and continuous link functions, replace the following variables in the field order.

* Keep the common Gaussian $q$ and the $H$ link law from section 1. Use independent site frames from the indicated quotient with their lift convention. Set $\sqrt t\, v_x=\operatorname{Ad}(g_x)q$, $U_e=g_x h_e g_y^{-1}$.
* Pull spinors back to those frames. On $\mathfrak t$ keep the original half-overlap and the independent algebraic spinor. On $\mathfrak m$ put $L=0$ and use the respective laws in section 3, namely $\eta=-\chi$ with exponent $C(D_{\mathfrak m}-1)$ in the original, or $\eta=0$ with exponent $-C$ in the filtered choice. Each exponent here means the skew matrix with the usual half. Restore the frames for laboratory-coordinate sources.
* Use these spin integrals **undivided** in the numerator, replacing their vacuum factors in (2). In particular do not multiply by the residual $\widetilde p_{\mathfrak m}^h$ a second time or divide at a zero. Only at the end divide by the common coefficient (3).

This follows by keeping the insertion during the same congruence. Every inserted rescaled heavy $L$ supplies a factor $s^{-1/2}$, so such terms vanish. The proof uses the augmented bounds of Scalar tails; a surviving coefficient at a zero of the complementary Pfaffian is allowed. If displacements and normal offsets of (5) are desired, the joint limiting measure includes the independent Gaussian terms of (7) **conditional on $q$**, with the modified spin integrals just given. Use compactly supported tests in a regular chart first and then bounded tests with negligible boundary. The conditional covariance may grow at a root wall, so unrestricted unscaled normal polynomials require an additional moment argument.

As an example, for $SU(2)$ with six scalars one obtains $t^3 Z(t)$ tending to the constant (2) with $r=1$, $k=2$, $|\mathcal W_G|=2$, and a Gaussian on $\mathbb R^6$ modulo common negation. For $G_2$ one gets the power $6$ and $|\mathcal W_G|=12$, for $E_8$ the power $24$. In both exceptional cases the six Cartan vectors share the same Weyl group action, independent of the possible small differences of individual roots. The lattice spin symbol and these determinant checks are in [the finite replay](check_extended_mass.py).


For a finite calculation [the dense model](extended_model.py) takes real adjoint links, the skew adjoint matrices of an orthonormal basis and a real scalar array in (5) coordinates **after** restoring the site frames. Its `doubled` routine builds the whole oriented matrix in $(L,\chi)$ coordinates. `Doubled.rows` changes original $(\eta,\chi)$ insertions to the same coordinates, including the optional conditioning factors on $L$. Use the inputs of `test_full_ap_box` in the replay as an example. This calculation checks individual configurations and does not integrate the scalar and gauge measures.