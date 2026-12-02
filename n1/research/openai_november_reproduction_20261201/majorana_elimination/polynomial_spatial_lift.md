# A finite-range positive Majorana proposal with differentiable link dependence

Wilson–Majorana B08/C14, [Issue 107][issue], following the [positive-mass comparison][prev]. Human operator Li Botao. Calculation by OpenAI Codex. The November [massive-QCD marked density][qcd] and [chiral SU(5) normalized reading][su5] use the same vacuum for the source and its denominator. We keep the original adjoint thermal operator $D_m$, the charge-normalized oriented Pfaffian $p_m$, and the complete original marked cofactors. Only the sampling density changes.

Let the spatial side be $N$ and the time length $n$. Choose $m\le0$, a clipping threshold $t>0$, and $0<a=t-m\le1/4$. On each time slice let $W_s$ be the covariant spatial Wilson half-Laplacian, with spectrum in $[0,6]$. At a spectral value $x=3(1-\cos\theta)$, $0\le\theta\le\pi$, take $k=\lfloor a^{-1/2}\rfloor$ and add the spin-independent real matrix $R(W_s)$ with
$$
 R(x)=32a\left[\frac{\sin(k\theta/2)}{k\sin(\theta/2)}\right]^4,
 \qquad R(0)=32a.                                                     \tag{1}
$$
Write $R$ for the direct sum of these shifts over slices, $p_{\rm aux}$ for the oriented Pfaffian of $D_m+R$ with the original charge matrix, and $Z_{\rm aux}$ for its partition against the original Wilson weight and Haar links. For $H_t(m)$ the product of original singular pairs hard-clipped below at $t$, and $Z_m$ the signed thermal partition,
$$
 p_{\rm aux}(U)\ge H_t(m)(U)>0,\qquad
 1\le \frac{Z_{\rm aux}}{Z_m}\le
 \exp[Cn a(1+N^3a^{3/2})].                                           \tag{2}
$$
At $n=N$, $\beta=4\log N/K$ with fixed $K>0$, $m=-d$, $t=d/2$ and $c_1/\beta\le d\le c_2/\beta$, the normalized signed likelihood under this positive proposal obeys
$$
 \sup_U\left|\frac{Z_{\rm aux}}{Z_m}\frac{p_m(U)}{p_{\rm aux}(U)}\right|
 \le \frac{Z_{\rm aux}}{Z_m}\le \exp(C_{c_2,K}N^4\beta^{-5/2}).       \tag{3}
$$

## Range, link derivatives and spectral cost

The second power of the sine ratio is the Fejér polynomial divided by $k$,
$$
 \frac1{k^2}\left[k+2\sum_{\substack{1\le j<k\\\mathrm{Fourier\ modes}}}
       (k-j)\mathsf T_j(1-x/3)\right],
$$
where $\mathsf T_j(\cos\theta)=\cos(j\theta)$. This follows by multiplying the geometric sum of $k$ unit phases by its conjugate. Squaring gives exact degree $2(k-1)$ in $x$. Thus (1) uses only paths of length at most $2(k-1)$ on the original slice. Its translation covariance includes translations of the complete gauge field. The coefficient has $0\le R\le32a$ for every field.

For fixed fine links, vary one link by a rotation through angle $u$ at unit angular speed in its adjoint $SO(3)$ representation. Each traversal in a covariant path uses Fourier frequencies $0,\pm1$ in $u$. A matrix element of the shift between unit vectors is a trigonometric polynomial of degree at most $2(k-1)$ bounded by $32a$ on the real circle. Bernstein's inequality, iterated in separate rotation parameters, gives
$$
 \|\partial_{u_1}\cdots\partial_{u_j}R\|
 \le32a[2(k-1)]^j.                                                     \tag{4}
$$
For repeated differentiations on one link use the corresponding ordered product of rotations on that link. Holding every other parameter real preserves the same degree and norm bound. A derivative entry vanishes unless a contributing spatial path visits each differentiated link. Equation (4) bounds the added matrix itself.

For $x\le a$, put $v=\theta/2$. Then $\sin v=\sqrt{x/6}$, $kv\le(\pi/2)k\sqrt{a/6}\le\pi/(2\sqrt6)$ and $\sin(kv)/(k\sin v)\ge2/\pi$. Consequently
$$
 2x+R(x)\ge2a,\qquad 0\le R(x)\le32a\min\{1,36/(k^4x^2)\}.            \tag{5}
$$
For $x>a$ the first inequality follows from $R\ge0$, and the upper bounds use $|\sin(kv)|\le\min(k|\sin v|,1)$. The [covariant spatial heat count][spatial] gives at most $C(1+N^3 z^{3/2})$ eigenvalues in $[0,z]$ on every slice. Count those below $a$ directly. On the shell $2^j a<x\le2^{j+1}a$ the weight is at most $Ca\,2^{-2j}$ since $k\ge a^{-1/2}/2$. Summing the count times this weight gives
$$
 \operatorname{Tr}_{s} R(W_s)\le Ca(1+N^3a^{3/2}).                    \tag{6}
$$
The fixed color and spin multiplicities are included in the constant.

## Signed normalization and complete insertions

Let $W_t$ be the temporal half-Laplacian with its original antiperiodic seam. By (5) the Hermitian part of $D=D_m+R$ satisfies
$$
 2\operatorname{Re}D=2(m+W_s+W_t+R)\ge R+2tI .
$$
The inverse exists, and the real Pfaffian stays positive by increasing the scalar mass at fixed $R$ to sufficiently large mass. With any two isometries $U_0,V_0$ on $2l$ source channels, take $E=[R^{1/2},\sqrt t\,V_0,\sqrt t\,U_0]$. Then $EE^\dagger\le2\operatorname{Re}D$ and
$$
 I-(I-E^\dagger D^{-1}E)^\dagger(I-E^\dagger D^{-1}E)
 = E^\dagger D^{-\dagger}(2\operatorname{Re}D-EE^\dagger)D^{-1}E\ge0 .
$$
Take the square compression from the first and third channel groups to the first and second. Its determinant has modulus at most one. Multiplying by $\det D$ and eliminating the identity block on the shared first group gives the determinant with upper left block $D-R=D_m$, borders $\sqrt t\,U_0,\sqrt t\,V_0^\dagger$, and zero lower right block. Choose the omitted left and right singular vectors for the smallest $2l$ singular values as the two borders. Taking the square root of its absolute value gives $t^l F_l(m)\le p_{\rm aux}$, where $F_l$ is the product of the largest remaining original pairs. This includes saturated and singular fields. Maximizing over $l$ gives $H_t(m)\le p_{\rm aux}$. [Original rectangular cofactor comparison][border]

The positive middle occupation block is $B_m=1+m+W_s$. It commutes with $R$. In the [coherent transfer][spatial] the middle-factor eigenvalue ratio on a given occupation is the product of $1+R(x)/(1+m+x)$ over unoccupied modes. Its logarithm lies between zero and $\operatorname{Tr}_{s}R/(1+m)$. The real symmetric spin-independent shift leaves both pairing shears intact. Conjugating the middle factor by the shears and the kinetic factors and imposing the original gauge projection preserve order. The positive one-step transfers obey the same order bounds. Min–max on their eigenvalues and the ordinary thermal trace of their $n$th powers yield (2) by (6).

Every marked one-history coefficient is reweighted with its own undivided original cofactor divided by $p_{\rm aux}$. Thus for each fixed set of $2l$ orthonormal test rows its absolute normalized estimator is at most $t^{-l}Z_{\rm aux}/Z_m$. General row sets carry their Gram volume. For the complete spatially summed and spin-projected Ward reading, multiply [the separated-source bound (6)][prev] by $Z_{\rm aux}/Z_m$ at $m=-d$, $t=d/2$. The two-history determinant requires two independent copies and the two original spin terms. Integration gives the original signed reading, with both physical clocks and all clover leaves. Its sign remains open.

## One-link conditional law on the running strip

At $m=-d$, $t=d/2$, $a=3d/2$, let $H=\operatorname{Re}(D_m+R)$. The inequality $H\ge tI$ and $H\ge W_s-dI$ imply $H\ge c(W_s+aI)$ by a fixed convex combination. In this section $n=N$ and $N\sqrt a\to\infty$, as on the stated running strip. The auxiliary fermion force, the derivative of $\log p_{\rm aux}$ under a unit-speed link rotation, satisfies
$$
 |\partial_u\log p_{\rm aux}|\le C,\qquad
 \left|\operatorname{Tr}\bigl[(D_m+R)^{-1}\partial_uR\bigr]\right|
 \le C\sqrt a .                                                        \tag{7}
$$
The second bound is identically zero on a temporal link.

For the proof put $B=I-W_s/3$ and let $F(B)$ be the normalized Fejér polynomial whose square occurs in (1). Its Chebyshev coefficients are nonnegative and sum to one. Write $\mathsf U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta$ for the second-kind Chebyshev polynomial. For any unit spin-color vector $e$ supported on one spatial site and one time slice,
$$
 \begin{aligned}
 \|(W_s+aI)^{-1/2}\mathsf T_r(B)e\|&\le C,\\
 \|(W_s+aI)^{-1/2}F(B)\mathsf T_r(B)e\|&\le C a^{1/4},\\
 \|(W_s+aI)^{-1/2}\mathsf U_j(B)e\|&\le C a^{-1/4},\qquad 0\le j\le 2k .
 \end{aligned}                                                        \tag{8}
$$
At either edge the local spectral mass in a width $z$ is bounded by $C(z^{3/2}+N^{-3})$. The same spatial heat bound that proves (6) applies on a diagonal matrix element. For $6I-W_s$ flip the sign of every spatial hop inside the random-walk expansion. Taking absolute values gives the same periodic scalar majorant even on an odd torus. The first estimate follows by summing $(x+a)^{-1}$ on dyadic shells starting at $a$. In the second estimate use $|F|\le\min(1,6/(k^2x))$ and $|\mathsf T_r|\le1$. The squared norm below $a$ costs at most $C(a^{1/2}+N^{-3}/a)$ and above $a$ each shell $x$ of size $z$ costs at most $Ca^2 z^{-3}(z^{3/2}+N^{-3})$. For the third estimate $|\mathsf U_j|^2\le\min((j+1)^2,9/[x(6-x)])$. Below $a$ the squared bound costs at most $C a^{-2}(a^{3/2}+N^{-3})$. Between $a$ and 3 the shell bound is $Cz^{-2}(z^{3/2}+N^{-3})$. Above 3 the factor $(x+a)^{-1}$ is bounded, and the upper-edge dyadic sum of $\min(C/a,C/(6-x))$ is bounded. Since $N^{-3}\le a^{3/2}$ eventually, these prove (8).

For the variation $E=\partial_u B$ on one spatial link the differentiated Chebyshev recurrence is
$$
 \partial_u\mathsf T_l(B)=\mathsf U_{l-1}(B)E+
 2\sum_{\substack{1\le r<l\\\mathrm{recurrence\ terms}}}
     \mathsf U_{l-1-r}(B)E\mathsf T_r(B).
$$
There are a bounded number of endpoint rank-one terms in $E$, of bounded norm. In $\partial_u(F^2)=(\partial_u F)F+F(\partial_u F)$ use the displayed recurrence for the first term and its adjoint for the second. Each trace against $(D_m+R)^{-1}$ pairs one $\mathsf U_j$ endpoint with one $F\mathsf T_r$ endpoint. The accretive inverse factorization bounds the pairing by the product of their $H^{-1/2}$ norms. By (8) this costs at most $C$ per term. Summing at most $2k$ terms per polynomial with the positive coefficients of $F$ and restoring $32a$ gives the second bound in (7). The original spatial or temporal hop derivative has a bounded number of unit-site endpoint terms, including the temporal seam sign. The first bound in (8) with $r=0$ bounds its full inverse trace by $C$. Applying $\partial_u\log p_{\rm aux}=\tfrac12\operatorname{Re}\operatorname{Tr}[(D_m+R)^{-1}(\partial_uD_m+\partial_uR)]$ proves (7).

Now hold every other link fixed. Write the varied fundamental link in the frame aligned with its six Wilson staples, with relative unit quaternion $q=(q_0,\mathbf v)$. The pure conditional is $d\nu_s\propto e^{s q_0}dH_{\rm Haar}$, where $0\le s\le6\beta$ is the stiffness times their resultant length. At zero resultant any frame suffices. The auxiliary conditional tilts this by $p_{\rm aux}$ evaluated with the exterior fixed. By (7) and bounded group diameter its density relative to $\nu_s$ is between $e^{-C}$ and $e^C$, uniformly in the exterior. More precisely, with $r=\arccos q_0$ and $\ell(q)=p_{\rm aux}(q)/p_{\rm aux}(1)$ in the aligned frame, $|\ell(q)-1|\le Cr$ and $\ell\ge e^{-C}$. The fixed factor two between quaternion angle and adjoint rotation angle is included in $C$.

For $s\ge1$ the pure conditional has $\mathbb E_{\nu_s}r^j\le C_j s^{-j/2}$ for each fixed $j\ge0$. In the radial integral use $1-\cos r\ge2r^2/\pi^2$ and $\sin^2 r\le r^2$ for the numerator, and integrate $0\le r\le s^{-1/2}$ for the denominator. If a scalar or matrix reading obeys $|Y(q)|\le C r^j$, the change of expectation is bounded by $C_j s^{-(j+1)/2}$, by writing it as $\operatorname{Cov}_{\nu_s}(Y,\ell-1)/\mathbb E_{\nu_s}\ell$. For the pure conditional, invariance under rotations of $\mathbf v$ and integration of an infinitesimal rotation of the $(q_0,v_i)$ plane give $\mathbb E_{\nu_s}v_i^2=\mathbb E_{\nu_s}q_0/s$ for each Cartesian component $i$. Also $\mathbb E_{\nu_s}q_0=1+O(s^{-1})$. The symmetric part of $\operatorname{Ad}q-I$ is $-2(|\mathbf v|^2I-\mathbf v\mathbf v^T)$ and vanishes to second angular order. Its skew part vanishes to first order and has zero pure mean. Consequently the symmetric and skew parts of the auxiliary mean rotation satisfy
$$
 \operatorname{Sym}\mathbb E_{\rm aux}[\operatorname{Ad}q\mid{\rm exterior}]
       =(1-4/s)I+O(s^{-3/2}),\qquad
 \|\operatorname{Skew}\mathbb E_{\rm aux}[\operatorname{Ad}q\mid{\rm exterior}]\|
       \le C/s .
$$
The first-order skew term cancels in the squared singular values. Undoing the alignment preserves the operator norm. Uniformly for each specified link on the running strip,
$$
 \sup_{\rm exterior}
 \big\|\mathbb E_{\rm aux}[\operatorname{Ad}U_{\rm link}\mid{\rm exterior}]\big\|
 =1-\frac{2}{3\beta}+O(\beta^{-3/2}).                                \tag{9}
$$
Indeed at large $s$ the norm is $1-4/s+O(s^{-3/2})$. Its upper envelope $1-4/s+C s^{-3/2}$ increases for sufficiently large $s$. On the remaining bounded interval of $s$ the conditional density has a uniform positive Haar floor. Haar averages the adjoint representation to zero, so there is a fixed strict norm gap there. Finally the flat exterior attains $s=6\beta$ and gives the matching lower bound. The earlier [one-link gauge marginal][pure] gives the same leading contraction for the pure Wilson conditional. Equation (9) includes the auxiliary fermion determinant in that conditional. An original marked conditional contains its own signed cofactor weight.

[pure]: independent_wilson_link_marginal.md

## Degree needed for this trace estimate

On the flat spatial torus consider any nonnegative scalar polynomial $P$ of degree $D$ on $[0,6]$ with $\|P\|_\infty\le C_0a$ and $P(0)\ge2a$. Markov's polynomial inequality on $[0,6]$ gives $\|P'\|_\infty\le D^2 C_0a/3$. Hence $P(x)\ge a$ for $0\le x\le c/(1+D)^2$ with fixed $c>0$. All flat momenta in a cube of side $c'/(1+D)$ centered at zero obey this Wilson energy bound, since $1-\cos u\le u^2/2$. The periodic spatial grid contains at least $c''[1+N^3/(1+D)^3]$ such modes. It follows that
$$
 \operatorname{Tr}_{s}P(W_s^{\rm flat})
 \ge c''a[1+N^3/(1+D)^3].
$$
To meet (6) along $a\downarrow0$ and $N\sqrt a\to\infty$ requires $1+D\ge c'''a^{-1/2}$. Thus (1) has the least possible **order of polynomial degree in this bounded-height scalar class**. The [previous box lift][box] already has range of this order and the same normalization exponent. The new shift is one polynomial on all translated slices and supplies the supported gauge derivatives (4).

[Finite rational replay](check_polynomial_spatial_lift.py). Internal OpenAI Codex reviewer `transfer_review` checked the spectral count, the bordered contraction with a general positive shift, the thermal normalization, the supported derivatives and the flat degree lower bound, supplied the square-root force estimate in (7), and reviewed (9).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[prev]: reflected_running_mass_cost.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_contractive_cofactors.md
[spatial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_spatial_spectral_lift.md
[box]: box_lift_seam_pressure.md
