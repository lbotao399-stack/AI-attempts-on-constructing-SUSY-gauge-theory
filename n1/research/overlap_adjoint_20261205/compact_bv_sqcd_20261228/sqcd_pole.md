# A nonzero chiral moment in the original soft SQCD measure

No change to the Yukawa interaction, no scalar factor beyond the original hopping, D potential and soft mass, no external vacuum selection, and no inverse spinor determinant are used here. At fixed sufficiently fine finite lattice and fixed positive gauge coupling we exhibit a full-color meson and gluino product whose normalized soft-mass limit is finite and strictly positive. The massless **empty** integral diverges. The proof computes the first surviving coefficient on a sector where the usual leading empty density is zero.

## 1. Result and formula

Use the hypotheses, signs and notation of [Meson angle sections 1–2](sqcd_phase.md), in particular $SU(N)$ with $1\le f\le N-2$ vectorlike pairs, $H=SU(d)$, $d=N-f$, and $y_+=y_-=y>0$ including $y=g/\sqrt2$. Use the **original** unmodified [Regulator (7)–(8)](regulator.md) with $\mathcal W=0$, $t>0$. Fix an integer $j\ge1$. On an even mesh of the unit torus choose $dj$ continuous nonnegative profiles $f_i$, each positive on an open set, sampled at the lattice sites. They may all be disjoint. Fix arbitrary meson sites $x_1,\ldots,x_j$, also allowing repetitions. The observable is
$$
      \mathcal O_j=\prod_{\ell=1}^{j}\det(\widetilde Q_{x_\ell}Q_{x_\ell})
                 \prod_{i=1}^{dj}\mathcal S_+(f_i),\qquad
       \mathcal S_+(x)=\tfrac12\sum_{a=1}^{N^2-1}
                 L_\lambda^a(x)^TC P_+ L_\lambda^a(x).              \tag{1}
$$
There is **no factor of $t$** on a meson. The sum uses the doubled gluino $L_\lambda=\lambda+\chi_\lambda$, specifying all coincident contacts by ordinary multiplication in the doubled exterior algebra. Its normalization is the same as [Chiral sectors (2)](simple_chiral.md), with no mesh factors in the profiles.

Write $\mathfrak m=\mathfrak{su}(N)\ominus\mathfrak h$ and $P_{\mathfrak m}=D_{\mathfrak m}^\dagger D_{\mathfrak m}$ on this **real** $H$ module. For links $h$ in $H$ let $\kappa(h)$ denote the defining index and put
$$
 \begin{split}
   T_j(h)&=\begin{cases}
       \det{}'(1-P_{\mathfrak m}(h))^{1/2},
         &\kappa(h)=j,\quad \dim_{\mathbb C}\ker(1-D_{\mathfrak m}(h))=2fj,\\
       0,&\text{otherwise},
          \end{cases}\\
   T_0^{\rm vac}(h)&=\det(1-P_{\mathfrak m}(h))^{1/2}
                                     =\widetilde p_{\mathfrak m}(h)^2.
 \end{split}                                                       \tag{2}
$$
The prime omits the indicated zero eigenvalues. Use the nonnegative square root. Equivalently on the index-$j$ part, $T_j$ is the square root of the coefficient of $u^{2fj}$ in $\det(1-P_{\mathfrak m}+uP_{\mathfrak m})$, since the nullity is at least $2fj$ there. Thus $T_j$ is continuous there through rank increases and bounded by one. Write $B_{H,j}$ as in [Meson angle (4)](sqcd_phase.md) for the pure unbroken insertion with the same profiles. The inherited weight is $\mathcal W_g$ on $H$ with the original normalization.

**Theorem.** On each such fixed lattice,
$$
 \boxed{\displaystyle
   \lim_{t\downarrow0}\langle\mathcal O_j\rangle_{G,t}
     =\left(\frac{2}{y^2}\right)^{fj}
      \frac{\displaystyle\int_{H^{4V}}\mathcal W_g(h)\,
                                      B_{H,j}(h)T_j(h)\,dh}
           {\displaystyle\int_{H^{4V}}\mathcal W_g(h)\,
                                      p_{\mathfrak h}(h)T_0^{\rm vac}(h)\,dh}.}
                                                                    \tag{3}
$$
This is $ (4/g^2)^{fj}$ times the indicated ratio when $y=g/\sqrt2$. The right side is strictly positive on all sufficiently fine even meshes for the fixed $j$ and profiles. The conjugate meson and negative-gluino word satisfies the reflected formula with index $-j$. The results allow all fixed positive couplings, with the mass limit at that cutoff. They do not give a positive lower bound uniform as the mesh is removed.

For example with one flavor in $SU(3)$, one ordinary meson times two positive centered gluino bilinears has a nonzero limit given by (3) with $H=SU(2)$. The three supports can be mutually separated. In contrast the product of the two bilinears alone vanishes by the exact two-angle selection rule. The coefficient in (3) has a regulator-dependent complementary determinant, which must not be replaced by the pure $H$ vacuum.

## 2. Restriction, domination and normal coordinates

The integrated numerator has support in the **large-group** defining index $j$ by [Meson angle (3)](sqcd_phase.md). Apply this selection with the entire scalar integral at fixed links, before introducing any cuts in the scalar charts. One can therefore insert $1_{\nu_F=j}$ for the numerator. This step would not follow from a selection rule for an absolute value. In this sector [Forced slots (1)–(2)](sqcd_forced.md) gives exactly the scaled bound of [Small mass (6)–(7)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers) after multiplication by $t^{f^2}$. Thus tightness, Gaussian tails and exclusion of the nonprincipal strata hold with the original bound. This is the point at which an estimate of (1) just by its ordinary scalar degree would fail.

Use a compact patch of [the principal quotient](principal_orbits.md) away from zero. Put $s=t^{-1/2}$, $\epsilon=s^{-1}$ and take the site frames of [Principal BV (4)](principal_bv.md), with $q$ the representative, $U$ a unitary normal frame, $E_q$ a real tangent frame and reference site $0$:
$$
       \Phi_x=s q+U v_x+i E_q b_x/s,\quad v_0=0,\qquad
       U_e^{\,\rm link}=\exp(X_e/s)h_e .                             \tag{4}
$$
The stabilizer is $H$ and fixes the normal frame. All color-coordinate changes in (1) are exact by gauge invariance. On bounded patches where the limiting weight is supported, $\nu_F$ agrees eventually with $\kappa(h)$ by the gap, continuity and the free extra colors at $h$. One can work on a slightly larger gapped neighborhood of the closed support, extending weighted coefficients by zero. At a boundary of zero limiting weight the bounds below still apply. The index is locally constant where used.

For clarity, the tree bounds allow passage to bounded sets in (4) before taking a pointwise limit. In the transported tree frame keep the root in the patch with bounded normal moment coordinate and the offsets, chord displacements and moments bounded. These events exhaust the scaled estimate by the root moment bound, as in [Small mass section 4](higgs_limit.md#4-normal-integration-on-the-principal-set). The other site frames then differ from the transported frame by $O(1/s)$ modulo $H$ by the smooth normal tube. Their $v_x$ remain bounded, the moments control $b_x$ by (8) of Principal BV, and the links are within $O(1/s)$ of $H$ by the orbit immersion on the compact patch. Conversely bounded (4) keeps the transported offsets and the quantities of the tree bound bounded, by the bond estimates and invariance of the leading constant under $H$. Thus the two localizations give the same exhaustion, allowing a slightly larger compact patch and fixed finite bounds before removing them. All choices of frames and cutoffs may be made with a partition of unity. It remains to compute one coefficient of the spin integral on (4).

## 3. Why the constant-background coefficient survives the fluctuations

Use $(\eta,L_\eta)$ for the original spinors and their sums. In the **broken gluino only** put $L_\lambda^{\mathfrak m}=\epsilon\,l$. Take out the Jacobian $s^{4kV}$, $k=\dim\mathfrak m$. Let $A(\epsilon)$ be the resulting skew matrix. It has a smooth expansion through $\epsilon=0$ on bounded patches, since the only growing Yukawa row before the division was the one from $s q$ and $\mathfrak h q=0$. Compare with the frozen matrix $A_c(\epsilon)$ using the same division, all links $h_e$ and all scalars $s q$. They have the **same** limit $A_0$: the $\mathfrak h$ Yukawa rows at $U v_x$ vanish since $H$ fixes $N_q$. The other finite offset rows multiply $\epsilon$. At $\epsilon=0$ the only appearances of $l$ are in its nondegenerate cross pairing with the summed matter tangent in the chiral frame $(S_q,U)$ of Paired mass.

We give the kernel argument in detail because a uniform $O(\epsilon)$ error for the full spin coefficient is far too weak. In the rest of this section take $\kappa(h)=j$. The nonfixed parts of $\mathfrak m$ and of $W$ are isomorphic real $H$ modules, each the realification of $f$ defining columns. In each of the two **original principal** spinors choose $2fj$ independent vectors of negative chirality in $\ker(1-D)$ on this nonfixed module. They exist since the index of each module is $2fj$, with complementary trace $-2fj$. At zero order:

* For the gluino each such vector with all other slots zero is in $\ker A_0$. Its only kinetic cross with the summed gluino in those colors has been multiplied by $\epsilon$.
* For matter, the principal vector has a kinetic cross with the summed matter in the same nonfixed colors. Compensate it by a unique $l$ in the nonfixed colors, using the invertible pairing just described. The entire nonfixed space lies in the tangent for both chiralities. The compensator has negative chirality as well. The resulting vector belongs to $\ker A_0$ since $l$ has no other zero-order entry.

Let $K_*$ be the span of these $4fj$ vectors. Extra null vectors anywhere in the form are allowed. Every vector in $K_*$ has **zero summed matter**, zero light gluino slots and possible $l$. The first variations satisfy
$$
             \left.(A'(0)-A_c'(0))\right|_{K_*\times K_*}=0 .       \tag{5}
$$
Indeed the varying Yukawa row has a factor of the summed matter, and the divided kinetic cross is the same for both matrices. The remaining variation comes from $C\dot D$ on each principal spinor. For a Ginsparg–Wilson matrix differentiating $\Gamma D+D\Gamma=2D\Gamma D$ between two eigenvectors at $D=1$ of the same chirality gives a zero matrix element: the respective coefficients of that matrix element on the two sides are $2\sigma'$ and $4\sigma'$ for that chirality $\sigma'$. Normality gives the required left eigenvectors. For the bilinear form one uses $u^T C$ as left eigenrow since $D^T C=CD$ and $\Gamma^T C=C\Gamma$. This proves (5) even when the link perturbation mixes broken and unbroken colors.

Extract the indicated product of bilinears in the rescaled variables. At order zero every row in it vanishes on $K_*$. Its first correction uses $\epsilon^2$ on a broken bilinear, because the real color sum is orthogonal between broken and unbroken components. In a basis starting with $K_*$, the exterior top coefficient must use $4fj$ coordinates from that subspace. Each nonconstant term of order $l\ge1$ in the skew matrix supplies at most two, and the constant matrix supplies none. The order-two insertion correction supplies at most two. Consequently the first possible order is $2fj$, and equality requires precisely $2fj$ first-order skew entries restricted to $K_*\times K_*$, with all other factors at order zero. By (5) this coefficient including its orientation is identical to the frozen one. This proves, for the spin integral with its gluino insertions $\mathcal R$,
$$
  s^{-4kV}\big(I_U(\Phi;\mathcal R)-I_h(s q;\mathcal R)\big)
                                    = O(\epsilon^{2fj+1}),\qquad
            s^{-4kV} I_U(\Phi;\mathcal R)=O(\epsilon^{2fj}).         \tag{6}
$$
One may take orthonormal bases of $K_*$ at individual links, with uniform bounds on compact patches: the argument uses only matrix norms and finite Taylor derivatives, with the fixed nonzero singular values of the orbit map bounded below on the patch. A smooth family of bases of a jumping eigenspace is unnecessary. If an additional zero makes the first possible coefficient vanish, (6) still holds.

## 4. Exact evaluation of the surviving term

At the frozen background (4) with all offsets zero, the broken bilinear terms integrate to zero by the **opposite axial rotation** of [Meson angle section 3](sqcd_phase.md#3-keeping-full-color-bilinears). Thus use (6) of [Paired mass](paired_mass.md) with $b=s y B_q$, the unbroken integral $B_{H,j}(h)$ in place of the empty adjoint, and the fixed normal factor $p_0^{f^2}$. After dividing by $s^{4kV}$ the result is
$$
   [y^{4k}D_q^4]^V\,p_0^{f^2} B_{H,j}(h)
       \left(\frac{\det M}{|\det M|}\right)^{-j}
       \det\!\left[I-P_{\mathfrak m}
                    +(s y B_q)^{-2}P_{\mathfrak m}\right]^{1/2} .   \tag{7}
$$
Here $D_q=\det B_q$ is the orbit Jacobian and $M$ the meson at the scaled representative $q$. The mass commutes with all the $H$ links. The kernel of $I-P_{\mathfrak m}$ is exactly $\ker(1-D_{\mathfrak m})$ by the overlap circle identity. The fixed part of $\mathfrak m$ gives no such kernel by the free AP signs. On the nonfixed part each singular direction of $M$ contributes one defining and one dual color copy, each with complementary nullity at least $j$ and with $B_q$ eigenvalue $\sqrt{s_i/2}$. Thus
$$
 \lim_{s\to\infty}s^{2fj}
        \det\!\left[I-P_{\mathfrak m}
                    +(s y B_q)^{-2}P_{\mathfrak m}\right]^{1/2}
       =\left(\frac2{y^2}\right)^{fj}|\det M|^{-j} T_j(h).          \tag{8}
$$
Indeed with exactly $2fj$ zeros in the real-module complexification the factors on those slots are $\prod_i(y\sqrt{s_i/2})^{-2j}$ after restoring the powers of $s$. Extra zeros give zero. The other factors converge to the reduced determinant in (2).

Each scaled meson $s^{-2}\mathsf M_{x_\ell}$ tends to $M$. Therefore the meson factors of (1) cancel the entire power of $s^{-1}$ in (6)–(8), the modulus denominator in (8) and the character in (7). The remaining coefficient is real and nonnegative at each limiting link. This cancellation is why the unscaled observable has a finite answer here although the simpler scalar moments of the bare measure diverge.

All bosonic Gaussian and Jacobian factors in the numerator are now exactly those of [Principal orbits (4)](principal_orbits.md), including the factor $[y^{4k}D_q^4]^V$ in (7), the same quotient and the same normalization of free fixed matter. The angular integral no longer has a phase. With the domination in section 2 this gives the scaled limit of the numerator. Divide by the positive scaled empty limit of Principal orbits to obtain (3). Tree links can be restored by invariance. If the index-$j$ sector is absent the numerator is zero, consistently with (2).

Finally $H=SU(d)$ has supported links with both the required adjoint compressions and exactly the complementary nullity of (2), by [Complement (1)](complement_kernel.md). On that open set $B_{H,j}T_j$ and the plaquette weight are strictly positive. This proves strict positivity of the numerator at every sufficiently fine fixed cutoff. The negative chirality calculation uses the conjugate coefficient and reversed orientation. The result is a fixed-cutoff, mass-removal theorem, with the index-matched cap. There is no assertion of a cutoff-independent chiral condensate or of equality to a proposed continuum SQCD superpotential.

See [the finite checks](check_sqcd_pole.py) for the heavy matrix, first-order restrictions, determinant cancellation and chiral selection.
