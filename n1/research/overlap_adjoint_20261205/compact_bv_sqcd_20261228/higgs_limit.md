# The small-mass limit for every real matter module

This extends the [one-flavor calculation](flat_directions.md) to all flavor numbers and arbitrary compact Lie groups. The main issues are changing stabilizers, the coupled Pfaffian with complex D-flat columns, and the simultaneous limit of **insertions**. We use a spanning tree to dispose of the nonconstant modes for a uniform bound and prove a slice estimate on the remaining finite-dimensional moment map. Neither a gap in the physical fermion matrix nor a nonsingular quotient is assumed.

## 1. Result

Use the actual finite integral of [regulator (1)–(9)](regulator.md), with $\mathcal W=0$, $g>0$, $y_+\ne0$, $y_-=\overline{y_+}$, and nonzero real orthogonal matter module $W$ of dimension $n$. Write $E=W\otimes\mathbb C$, $\mu_a(z)=i z^\dagger T_a z$ with $T_a$ acting on $W$. Norms on $E$ are Hermitian, and real volumes use their real parts. Write $d=\dim G$ and define
$$
 k=\max_{w\in W}\dim_{\mathbb R}\mathfrak g w,\qquad m=n-k\ge1,\qquad
 l=4V-(V-1)=3V+1 .
$$
Indeed $Xw$ is perpendicular to the real vector $w$. Let $R^2=\sum_x\|\phi_x\|^2$ and $Z(t)$ be the vacuum integral, $Z_{\rm abs}(t)$ the same integral using the absolute value of the **whole** Pfaffian.

**Theorem.** There is a finite $C>0$ such that at fixed lattice and couplings
$$
      t^m Z(t)\ \longrightarrow C,\qquad
      t^m Z_{\rm abs}(t)\ \longrightarrow C\quad(t\downarrow0).                \tag{1}
$$
The normalized law of $tR^2$ tends to the unit-rate Gamma law of shape $m$, including every fixed polynomial moment. This law is independent of the limiting gauge-invariant link observables. The statement about signed or complex measures means convergence on continuous tests of at most polynomial growth and vanishing relative phase error in total variation against the absolute law. In particular
$$
 \lim_{t\downarrow0}t\langle R^2\rangle_t=m,\qquad
 \lim_{t\downarrow0}\frac{Z_{\rm abs}(t)}{|Z(t)|}=1 .
$$
At sufficiently small positive $t$ the denominator is nonzero. There is no tight probability limit for the unscaled squarks in this order of limits. The D-flat set at infinity controls even the signed leading power. Cancellation between strata cannot remove it.

For the formula put $\mathcal C=\mu^{-1}(0)$. At $z\in\mathcal C$ write
$$
 H=G_z,\quad\mathfrak g=\mathfrak h\oplus\mathfrak m,\quad
 L_z:\mathfrak m\to E,\quad L_z X=Xz,\qquad
 T_z=L_z\mathfrak m,\quad N_z=(T_z+iT_z)^\perp .
$$
Here $T_z$ is real. Write $\mathcal C_*$ for the locus where $\dim T_z=k$ and **all of $H$ fixes $N_z$ pointwise**. Define $D_z=\sqrt{\det_{\mathfrak m}(L_z^*L_z)}$ using the real metric. On this locus $d\Sigma$ is the Euclidean surface measure of dimension $2n-k$. Use the invariant Riemannian metric of the regulator for $\operatorname{vol}G,\operatorname{vol}H$, with counting measure for a finite group. Integrals $dh$ themselves use probability Haar.

Fix a spanning tree on the site graph, with one root. Write $h$ for unit tree links and the $l$ other links in $H$. Let $\tau_\Lambda$ be the determinant of the scalar graph Laplacian with root row and column removed, with each positive lattice bond counted once, also for periods two. Let $\mathcal W_g(h)$ denote the original product plaquette density, and set
$$
 p_B(h)=\operatorname{Pf}(C_{\rm spin}D_B(h)),\qquad
 \tilde p_B(h)=\operatorname{Pf}(C_{\rm spin}(1-D_B(h)))
$$
for the real $H$-modules indicated below. The $C$ of (1) is unrelated to the spin matrix $C_{\rm spin}$. For every continuous gauge-invariant link spectator $F$, the leading coefficient in $t^m Z_F(t)$ is
$$
\begin{aligned}
 C_F={}&K_\Lambda\,p_{\mathbf1}(1)^m
 \int_{\mathcal C_*} e^{-V\|z\|^2}\frac{d\Sigma(z)}{D_z}
  \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^l\\
 &\hspace{12mm}\cdot\int_{H^l}\!dh\ F(h)\,\mathcal W_g(h)\,
                       p_{\mathfrak h}(h)\,\tilde p_{\mathfrak m}(h)^2,\\
 K_\Lambda={}&
   \pi^{-nV}\left(\frac{\sqrt{2\pi}}{2g}\right)^{kV}
       \pi^{2kV+m(V-1)}\tau_\Lambda^{-m}|y_+|^{4kV}.
\end{aligned}                                                               \tag{2}
$$
Here $\mathfrak h,\mathfrak m$ carry the restricted adjoint actions, $\mathbf1$ is one real singlet and $C=C_1$. Integrands involving overlap operators are used only on the supported links with the usual weighted zero extension. Formula (2) allows for changes of orbit type. It requires no a priori classification of the principal stabilizer. Section 6 gives the general polynomial source prescription.

For **fundamental $SU(N_c)$ SQCD**, write $N=N_c$, $f=N_f$. Real $W$ consists of $f$ complex defining columns viewed as real. A generic real vector has span of complex dimension $\min(f,N)$. A special unitary transformation fixing all those columns acts as $SU(N-f)$ on the complement for $f<N$ and is the identity for $f\ge N$. Hence
$$
 \begin{array}{c|c|c|c}
 & k&m&H\text{ on }\mathcal C_*\\ \hline
 1\le f<N& 2Nf-f^2 & f^2 & SU(N-f)\\
 f\ge N & N^2-1 & 2Nf-N^2+1 & 1
 \end{array}                                                                 \tag{3}
$$
For complex $z$ use the span of the $Q,\widetilde Q^\dagger$ columns together. The stabilizer is still exactly special unitary on the complement. The rank condition forces the stated type, taking $SU(1)=1$. In particular for $f\ge N-1$ **all** gauge-invariant link readings tend to their flat values. The leading pole is $t^{-1}$ for one pair and $t^{-4}$ for two pairs of $SU(3)$. A general $W$ need not have this flat link limit. One adjoint of a compact connected simple group has $m=\operatorname{rank}G$ by the regular Cartan stabilizer. For $f$ copies of the defining real vector of $SO(N)$, $f\le N$, one gets $m=f(f+1)/2$ by fixing $f$ independent real vectors. For a neutral field $k=0$, the scalar factor in (2) reduces to $(V\tau_\Lambda)^{-n}$, as follows also by removing the constant eigenvalue from the free Laplacian.

The result is a **finite frozen-cutoff** statement about this Yukawa regulator, including the auxiliary spinors. Its constants depend on the entire box. It neither justifies interchanging cutoff, volume and mass limits nor picks a point on the physical moduli space.


## 2. The moment estimate, including singular strata

The following finite-dimensional lemma is responsible for the power in (1). For any $c>0$ and $s\to\infty$,
$$
 s^k e^{-c s^2|\mu(z)|^2}\,d^{2n}z
 \ \rightharpoonup\
 \left(\frac{\pi}{c}\right)^{k/2}\frac{d\Sigma(z)}{2^k D_z}
                   \quad\text{on }\mathcal C_* .                            \tag{4}
$$
Convergence holds on compactly supported continuous tests and with Gaussian tails times any fixed polynomial. In particular the left measures have uniformly bounded mass on each fixed ball for $s\ge1$. The conclusion includes $k=0$, where the Lie algebra acts trivially, the moment vanishes identically, and a finite component group can move a generic vector.

**Local geometry.** The maximal complex rank of $X\mapsto Xz$ on $\mathfrak g_{\mathbb C}$ is $k$. Its minors are polynomials and the real form is Zariski dense, so the maximum is attained on $W$. If $\mu(z)=0$, then $\langle Xz,Yz\rangle$ is real for real $X,Y$. Indeed its difference from the conjugate is $-z^\dagger[X,Y]z=0$. Thus $T_z\perp iT_z$ for the real metric and the real and complex orbit ranks agree there. Put $k_0=\dim T_z$ for a base point of the zero set. The derivative of the moment in the directions $i b,\ b\in T_z$ is $2L_z^*b$ in $\mathfrak m$ and zero in $\mathfrak h$. Directly, $d\mu_X(i b)=2\operatorname{Re}\langle Xz,b\rangle$.

The complex $H$-module $N_z$ admits an invariant real form. Indeed $E$ is the complexification of a real representation and $T_z+iT_z$ is also, with real form $T_z$. To see this property passes to the complement, decompose into unitary irreducibles. A pair of nonisomorphic conjugates has equal multiplicities in both modules, hence in the difference. For a self-conjugate irreducible an equivariant antiunitary structure squares to $+1$ or $-1$ by Schur's lemma. In the latter case a real form on its isotypic block requires even multiplicity, since the matrix on the multiplicity space must satisfy $B\bar B=-1$, and conversely use two-by-two real skew blocks. This condition too passes to the difference. In the former case use ordinary conjugation on the multiplicities.

Near $z$ use coordinates
$$
       \exp X\,(z+i b+u),\qquad
       X\in\mathfrak m,\quad b\in T_z,\quad u\in N_z .
$$
Their derivative at the origin is an isomorphism. In the moving frame, the $\mathfrak h$ component of the moment is **exactly** the moment $\mu_N(u)$ of $H$ on $N_z$. Indeed $\mathfrak h$ kills $z$, preserves $T_z$ and $N_z$, and $i b$ alone has zero $\mathfrak h$ moment by the real pairing on $T_z$. Replace $b$ by $a=\mu_{\mathfrak m}(z+i b+u)$ using the derivative just computed. Thus
$$
                      |\mu|^2=|a|^2+|\mu_N(u)|^2 .                             \tag{5}
$$

Let $k'$ be the maximum complex orbit rank on $N_z$ for $\mathfrak h_{\mathbb C}$. Then $k=k_0+k'$. To prove the upper bound, $(X,u)\mapsto \exp X(z+u)$ with $X\in\mathfrak m_{\mathbb C}$ has invertible complex derivative at zero. These matrix exponentials normalize the complexified Lie algebra image. At $z+u$ the $\mathfrak h_{\mathbb C}$ directions have rank at most $k'$, proving the upper bound on an open set and hence everywhere by polynomial minors. For the lower bound take a small $u$ attaining $k'$. The $\mathfrak m_{\mathbb C}$ columns still project invertibly onto $T_z+iT_z$, while $\mathfrak h_{\mathbb C}u$ lies in $N_z$. This proves the equality.

For nearby points on the zero set ($a=0$), the actual real rank is $k_0+\dim_{\mathbb R}\mathfrak h u$. For detail, the point before $\exp X$ lies in the Euclidean normal slice of the compact orbit $Gz$. On a sufficiently small tube its nearest orbit point is uniquely $z$, so its stabilizer is contained in $H$. The solution $b=b(0,u)$ is $H$-equivariant by uniqueness, since the projections and equations are equivariant. Thus the stabilizer is exactly $H_u$. The tube fact follows from the ordinary normal exponential chart of a compact embedded submanifold, or from its invertible derivative along the zero section and a compactness argument for uniqueness.

**Induction proof of (4).** If the Lie algebra has a nonzero fixed subspace, split it off orthogonally. The moment ignores it. The connected part of the estimate and the rank statement then follow by integration in those variables and induction. When the whole action is infinitesimally trivial the assertion before removing exceptional components is ordinary Lebesgue integration. Otherwise away from zero and after this reduction each zero of the moment has $k_0>0$. The space $N_z$ has complex dimension $n-k_0<n$. Apply the induction hypothesis on that space, whose real form was just established. In (5) the factor $s^{k_0}e^{-cs^2|a|^2}da$ is an ordinary Gaussian approximate identity times $(\pi/c)^{k_0/2}$. Multiply by the smooth chart Jacobian and use $k=k_0+k'$. Uniform convergence against the compact family of translated chart tests follows from the mass bound and a finite uniform approximation. By the rank statement the limit in the chart is supported, up to measure zero, where the rank is $k$. Off the zero set decay is exponential. A finite covering proves both convergence and the mass bound on a closed annulus.

There is no extra mass at the origin. On the dyadic annulus of radius $r$, homogeneity $\mu(rz)=r^2\mu(z)$ and the unit-annulus bound give $C r^{2n-2k}$ for the scaled mass, also when $sr^2<1$ by the trivial volume bound. This is summable toward zero since $n-k\ge1$. At infinity it is summable after any Gaussian with polynomial weight. This completes the induction for the maximal-rank locus.

At a maximal-rank point $k'=0$, the Lie algebra of $H$ kills $N_z$. Its component group acts through a finite group. By the slice description nearby points of $\mathcal C$ have stabilizer conjugate to $H_u$. Off a finite union of proper linear fixed spaces in $N_z$, this is the kernel of the $H$ action on $N_z$. The nearby normal space projects isomorphically to $N_z$ by continuity and the projection intertwines this kernel. Thus the full stabilizer then fixes the new normal space. This discards only a surface null set, by a countable cover. Around a point of $\mathcal C_*$ the same argument gives constant stabilizer type and smooth coordinates. The normal derivative at such a point has Jacobian $2^kD_z$, and (5) has no $\mathfrak h$ term there. Ordinary Gaussian integration in the normal directions gives precisely (4). The limiting measure is nonzero, since a real vector of maximal rank exists and the regular slice has positive surface measure. This proves the lemma also for disconnected $G$.

## 3. A bound that keeps the broken-fermion powers

Use a change of variables along the fixed tree. Parallel transport all fields to the root frame. The original tree links integrate to one by covariance, and the remaining links are independent probability Haar variables before weighting. This is a triangular Haar identity, with no gauge determinant. For noninvariant sources average over the original site frames first. Write $v$ for the root squark and $v+\delta_x$ for the other transported squarks. The tree kinetic term is a positive definite quadratic form in the $\delta_x$ with $\delta_{\rm root}=0$.

Let $\sigma_i(v)$, including zeros, be the real singular values of $X\mapsto Xv$ on the whole $\mathfrak g$. Write
$$
                            B(v)=\prod_{i=1}^d(1+\sigma_i(v)).
$$
For fixed $c>0$ the following bounds are uniform in $v$, with constants allowed to depend on the finite lattice and representation:
$$
 \begin{aligned}
 &\int_G e^{-c\|U v-v\|^2}\,dU\le C/B(v),\\
 &\int_E (1+\|\delta\|)^j e^{-c\|\delta\|^2-c|\mu(v+\delta)|^2}
                                           \,d\delta\le C_j/B(v),\\
 &|\operatorname{Pf}A|\le C(1+\|\delta\|)^a B(v)^{4V}.
 \end{aligned}                                                               \tag{6}
$$
In the last line $\delta$ now collects all site offsets. The bound holds also for every fermionic coefficient tested by bounded rows, with a changed constant.

For the first inequality cover $G$ by finitely many sets of small diameter. In a set meeting $\{\|Uv-v\|\le L\}$ translate by one point of the intersection. The translated intersection lies in a fixed exponential chart and satisfies $\|(\exp X-1)v\|\le2L$. There $\|(\exp X-1)v\|\ge c'\|Xv\|$ by the convergent power series with $\|X\|$ small in the representation. The singular axes of the linear map and bounded Haar Jacobian give volume at most $C(1+L)^d/B(v)$. Sum over unit shells of $L$ with the Gaussian. For the second, on $\|\delta\|\le j_1+1,\ |\mu(v+\delta)|\le j_2+1$ one has
$$
        |\mu(v)+d\mu_v(\delta)|\le j_2+1+C(j_1+1)^2.
$$
The adjoint of $d\mu_v$ is, up to a sign, $X\mapsto 2iXv$, with singular values $2\sigma_i(v)$. In singular coordinates this intersection has volume bounded by $B(v)^{-1}$ times a polynomial in $j_1,j_2$ independently of its center. Sum both shells with the two Gaussians.

For the Pfaffian use $(\eta,L_\eta)$ coordinates. Rotate the color of $L_\lambda$ to the real singular basis at $v$. Divide each of its four spin coordinates at each site in direction $i$ by $1+\sigma_i(v)$ by congruence. The only large rows are the Yukawa rows, now bounded by $C(1+\|\delta\|)$ since their complex norms at $v$ equal $\sigma_i(v)$ times the fixed coupling and spin factor. All overlap matrices are bounded on the supported links. A polynomial estimate on the rescaled Pfaffian gives the last inequality. For inserted rows use [the augmented Pfaffian](regulator.md#2-the-one-gluino-result) and perform exactly the same congruence. The extra row norms do not increase.

Finally the full kinetic term dominates
$$
               c_\Lambda\!\left(\sum_{x\ne0}\|\delta_x\|^2+
                      \sum_{e\notin {\rm tree}}\|U_e v-v\|^2\right).
$$
Indeed bound each $\|U_e v-v\|$ by the corresponding kinetic difference plus its two offsets, and use the tree bound. Applying (6) to the $l$ chords and $V-1$ offsets cancels **all** powers of $B(v)$, since $4V-l-(V-1)=0$. At fixed root the resulting absolute estimate, including the scalar potential, is
$$
                            C e^{-t\|v\|^2-c|\mu(v)|^2}.                      \tag{7}
$$
For polynomial sources in $\sqrt t\,\phi_x$ allow an extra fixed polynomial in $\sqrt t\,\|v\|$ for $0<t\le1$. All constants may be taken with a fraction of the kinetic and D energy reserved. Thus large values of the offsets, chord displacements $\|U_ev-v\|$, or any $|\mu(\phi_x)|$ have uniformly Gaussian tails in this estimate.

In (7) set $v=t^{-1/2}z$ and multiply by $t^m$. The result is precisely bounded by the measures of (4) with $s=1/t$ and Gaussian tail. No inversion of a small singular value appears here. Consequently it suffices to compute on compact patches approaching $\mathcal C_*$, since the complement of an exhausting collection of such patches has arbitrarily small scaled mass. More explicitly choose a compactly supported cutoff equal to one on a compact subset carrying all but $\epsilon$ of the limiting dominating measure and supported in the regular charts. Apply (4) to one minus the cutoff with the Gaussian weight. This step is needed before taking a saddle limit on principal orbits.


## 4. Normal integration on the principal set

On a compact patch of $\mathcal C_*$ choose smooth orthonormal frames and put $s=t^{-1/2}$ **in this section and below**. Use the following coordinates:
$$
 \begin{array}{ll}
 \phi_x=s z+a_x+u_x+i b_x/s, &
      a_x,b_x\in T_z,\quad u_x\in N_z,\quad a_0=u_0=0,\\
 U_e=\exp(X_e/s)h_e,\quad e\text{ a chord}, &
      X_e\in\mathfrak m,\quad h_e\in H .
 \end{array}                                                               \tag{8}
$$
At the root this is the nearest normal chart $v/s=z+i b_0/s^2$ to the moment zero set. The root volume is $s^{2m}(1+o(1))\,d\Sigma\,db_0$, as the $k$ normal lengths each contribute $s^{-2}$ after scaling out $s$ in all $2n$ ambient coordinates. At another site the volume is $s^{-k}da_x\,du_x\,db_x$ conditional on the root. The chord Haar factor is
$$
  s^{-k}\frac{\operatorname{vol}H}{\operatorname{vol}G}(1+o(1))\,dX_e\,dh_e .
$$
These formulas include a discrete stabilizer and apply in local trivializations of $H$. The metric is bi-invariant. For any bounded range of the variables in (8) all errors are uniform on a compact patch.

Conversely, the tail bounds of section 3 suffice to restrict to such bounded ranges, in the limit. On the patch $\mu(v)$ controls $b_0$ since the transverse derivative is bounded below. The offsets then control $a_x,u_x,b_x/s$. The moment at site $x$ has linear part $2L_z^* b_x$ and remaining part $\mu(a_x+u_x+i b_x/s)$, bounded by the square of the offset from $s z$. Thus the moment and the preceding bounds control $b_x$. Likewise $\|U_e v-v\|$ bounded implies $U_e z\to z$ and hence membership in a small tube of the stabilizer, uniformly on the patch by compactness and constant orbit type. There $s\|U_e z-z\|$ controls $\|X_e\|$ by the exponential-chart estimate. This justifies the local changes of variables and limiting integrations using cutoffs, without a global bound on the inverse orbit map.

The mass factor tends to $e^{-V\|z\|^2}$. At a site the limiting moment is
$$
                          2 L_z^* b_x+\mu(a_x+u_x).
$$
Its $\mathfrak h$ component vanishes because $H$ fixes $N_z$, acts on $T_z$ by a real orthogonal representation, and $T_z$ has real inner products. Integrate the shifted Gaussian in $b_x$ to obtain $(\sqrt{2\pi}/(2g))^k/D_z$ at **every** site. The limiting kinetic energy is
$$
 \sum_{\mathrm{tree}}\|a_y-a_x\|^2+
 \sum_{\mathrm{chords}}\|X_e z+h_e a_y-a_x\|^2+
 \sum_{\mathrm{all\ bonds}}\|u_y-u_x\|^2 .                                  \tag{9}
$$
Integrating each $X_e$ gives $\pi^{k/2}/D_z$ independently of $h_e,a_x,a_y$. The tree differences of $a$ have Jacobian one, giving $\pi^{k(V-1)/2}$. The $m$ complex singlet directions give $\pi^{m(V-1)}\tau_\Lambda^{-m}$. It remains to prove that the leading Pfaffian does not change these integrations.

## 5. Chiral saturation and sign at complex D-flat backgrounds

Split the adjoint into $\mathfrak h,\mathfrak m$. In $(\eta,L_\eta)$ coordinates rescale only the $4kV$ entries of $L_\lambda$ in $\mathfrak m$ by $s^{-1}$, producing $s^{-4kV}\operatorname{Pf}A$. The rescaled matrix has a finite limit. The only order-$s$ Yukawa terms before this operation were along the broken colors. Write $U_z$ for a unitary frame from $\mathfrak m_{\mathbb C}\oplus\mathbb C^m$ to $E$ with first columns
$$
                         L_z(L_z^* L_z)^{-1/2}
$$
and remaining columns an orthonormal basis of $N_z$. This is possible since the Gram on $T_z$ is real. $U_z$ intertwines $H$, with the **trivial** action on the last $m$ coordinates. Use $U_z$ on the positive and $\bar U_z$ on the negative chirality of the summed matter column $L_\psi$. The determinant cost is $(\det U_z)^2(\overline{\det U_z})^2=1$ at each site. The frame can be local. There is no phase choice of a square root of a determinant.

Every rescaled $L_\lambda^{\mathfrak m}$ must pair with a first-column $L_\psi$, since all other entries in that row now vanish. This uses exactly the $4kV$ tangent coordinates. Indeed $Y^+_a(z)=-i(T_a z)^\dagger$, so the color block on these columns is $-i(L_z^*L_z)^{1/2}$, with conjugate on the other chirality. Each Weyl block of $C_{\rm spin}$ has determinant one. The Pfaffian of the ordered cross block therefore gives
$$
            \big[|y_+|^{4k} D_z^4\big]^V.                                    \tag{10}
$$
The extra sign $(-1)^{4kV(4kV-1)/2}$ is one, and permutations of whole four-spin packets are even. Reordering site-spin-color into such packets has even sign, by $6\binom r2$ crossings for $r$ colors. For $X\in\mathfrak h$ the finite Yukawa row from $X(a_x+u_x)$ belongs to $T_z$ and has no normal component. Thus it is killed by the saturation. All $\mathfrak m$ offset corrections were divided by $s$. This proves independence from the offsets.

The unbroken gluino and its normalized algebraic pair give $p_{\mathfrak h}$. The original broken gluino with $L_\lambda^{\mathfrak m}=0$ has skew matrix $C_{\rm spin}(D_{\mathfrak m}-1)$ and gives $\tilde p_{\mathfrak m}$ since $(-1)^{2kV}=1$. For the matter one must take care that $T_z+iT_z$ need **not** be a real coordinate summand of the original $E$. The following argument gives the second $\tilde p_{\mathfrak m}$ without that assumption.

* Decompose $W$ over the reals into its $H$-fixed space and its orthogonal complement. The entire nonfixed complexification lies in $T_z+iT_z$. Every one of its summed coordinates has been exhausted, for both chiralities. The remaining original nonfixed coordinates give $\operatorname{Pf} C_{\rm spin}(D-1)$ on that real module. It is orthogonally equivalent to the nonfixed part of $\mathfrak m$ because $U_z$ intertwines their complexifications. Explicitly a real linear combination of the real and imaginary parts of a complex invertible intertwiner is invertible for some real coefficient, by the determinant polynomial evaluated at $i$. Its real polar part is an orthogonal intertwiner.
* On the fixed subspace the links act identically. Both $D_0$ and $1-D_0$ of the free cut lattice are invertible. Eliminate just the original fixed spinors in $(\psi,L_\psi)$ by the skew Schur complement. The remaining free summed-column form is $C_{\rm spin}D_0/(1-D_0)$, since the diagonal and cross blocks before $C_{\rm spin}$ were $D_0-1,-1,1$. It anticommutes with chirality after stripping $C_{\rm spin}$, by the Ginsparg–Wilson identity. Thus **any** fixed-color unitary change on the positive and conjugate change on the negative chirality preserves this form by $U^T\bar U=1$. Use the fixed part of the frame above. Every exhausted fixed direction contributes the free $D_0-1$ Pfaffian from the elimination, while each of the $m$ unexhausted directions restores the full free pair and gives $p_{\mathbf1}(1)$. This computation is confined to the genuinely free block.

Consequently the remaining matter factor is $\tilde p_{\mathfrak m}\,p_{\mathbf1}(1)^m$. The proof allowed rank loss everywhere on the interacting $H$-modules. Along with (10) the limiting rescaled Pfaffian is nonnegative at **every** supported limiting link, by the real interpolation of [regulator (4)](regulator.md) for $D$ and $1-D$. The sign is strictly positive near all links one. At a zero of the gauge weight use smooth zero extension, justified by the uniform gap on the closed support. No claim of pointwise positivity of the original finite-$t$ Yukawa mixture enters this argument.

## 6. Conclusion and all source words

The $s$ powers other than the root cancel, $4kV-k(l+V-1)=0$. The power of $D_z$ is $4V-V-l=-1$. The scalar normalization is $\pi^{-nV}$. Equations (8)–(10) therefore give (2) on each compact patch, and (4), (7) allow removal of the cutoffs. The same argument for the absolute value gives the same coefficient at $F=1$, which is strictly positive. This proves (1). For a complex density $a$ the estimate
$$
 \left(\int \big|a-|a|\big|\right)^2
     \le 2\int |a| \left(\int |a|-\operatorname{Re}\int a\right)
$$
follows by Cauchy–Schwarz and proves the phase assertion after normalization.

The surface $\mathcal C_*$ is conical, $D_{rz}=r^k D_z$ for $r>0$, and the subgroup, its modules and the inner integral are constant on rays. Thus the radial measure is $r^{2m-1}e^{-Vr^2}\,dr$. In (8) one has $tR^2\to V\|z\|^2$, yielding the Gamma law, independent of the links. The moment convergence also follows by retaining half the mass Gaussian in (7). At fixed $\mathcal W=M_0\phi^T\phi/2$ with $M_0\to0$ replace $t$ throughout by $t+|M_0|^2$ in the scaling. The extra constant Hessian in the rescaled matrix tends to zero, so the same limiting law holds.

**All polynomial coefficients.** For an insertion polynomial in the rescaled scalars, the original fermions and their auxiliaries with continuous link coefficients, use (2) with the following replacement of its fermion factors. Apply the tree frame to the source, retaining the site-frame average for a gauge-dependent word. Set all transported $\sqrt t\,\phi_x=z$. Keep the original $\lambda,\psi$ and only the following summed coordinates:
$$
   L_\lambda\in\mathfrak h,\qquad
   L_\psi=P_+ U_z(0,l)+P_- \bar U_z(0,l)
$$
with $l$ a new full spin column of $m$ colors at each site. Lie algebra notation on odd columns is understood componentwise. Use $X_\eta=L_\eta-\eta$ also inside the insertion. Replace $p_{\mathbf1}(1)^m p_{\mathfrak h}\tilde p_{\mathfrak m}^2$ in (2) by the **undivided** Berezin integral on these remaining coordinates with exponent
$$
 \frac12\sum_{\eta=\lambda,\psi}
 \left[\eta^TC_{\rm spin} D_\eta(h)\eta
       -(L_\eta-\eta)^TC_{\rm spin}(L_\eta-\eta)\right].                      \tag{11}
$$
Use the inherited orientation of whole spin packets. Changing the normal frame costs determinant one. Indeed a broken $L_\lambda$ in the insertion has a factor $s^{-1}$, and with none present the forced pairs in (10) still exhaust all summed tangent matter coordinates. This proves the replacement on each chart by exterior expansion. The augmented estimate (6) and (7) justify passage to the limit for every fixed word, including words at a zero of a remaining Pfaffian. Normalized limits divide once by the vacuum coefficient in (2). Unscaled homogeneous scalar words have the corresponding powers of $t^{-1/2}$ before this statement, and a vanishing leading coefficient does not evaluate their subleading term.

A useful special case for interpreting (11) is $f\ge N-1$ in (3). All chord links are then trivial at the limit, but the surviving fermions include free $C_{\rm spin}(D_0-1)$ blocks. Replacing this state by a smaller pure SYM vacuum or retaining only an index factor loses physical source information.
