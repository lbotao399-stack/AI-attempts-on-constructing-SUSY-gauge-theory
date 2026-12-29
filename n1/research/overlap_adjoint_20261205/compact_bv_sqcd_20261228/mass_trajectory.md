# Supersymmetric quark masses, the infrared threshold and the physical charges

This variant of [the four-space theorem](singlets.md) uses **no soft scalar mass**. It works for every compact group and real orthogonal matter representation and permits a specified physical quark mass, including zero. At an infrared threshold an additional random constant scalar survives. The global supersymmetry algebra alone does not distinguish that limit from the single-vacuum one. We also prove [convergence of marked microscopic Ward rows](ward_limit.md) on this weak trajectory.

## 1. Scaling and conclusions

Keep $a=\ell/\sqrt N$, $L=Na$, $N$ even and the same normalized compact and matter prescription, including all algebraic pairs, as in [singlets section 1](singlets.md#1-trajectory-and-observable-domain). Use instead
$$
         t=0,\qquad \mathcal W_N(\phi)=M_N\phi^T\phi/2,\qquad
                 M_N=a m_N>0,\quad m_N\longrightarrow m\ge0 .                \tag{1}
$$
The mass is in the scalar and spinor parts, including the superpotential Hessian. Different orthogonal gauge modules can use different such masses. The simplest choice is $m_N=\sqrt{m^2+L^{-2}}$. Use the weak selection of [singlets (3)](singlets.md#2-one-selection-for-all-source-coefficients) with the massive flat target specified below, and if testing Ward insertions include [the enlarged array](ward_limit.md). This selects a single nonzero bare coupling at each cutoff after the masses are chosen. As before $0<g_N<e^{-N}$, with the further finite tests essential. Every selected full partition function has positive real part.

**Theorem.** If $L^2 m_N\to\infty$ on all matter modules, the invariant correlations on the full test domain of that theorem tend to the free singlet theory on four-space with the same vector multiplets and with, in each massive or massless matter summand,
$$
       \langle u_+ u_-^T\rangle(p)=\frac I{p^2+m^2},\qquad
       \langle \xi\xi^T\rangle(p)=
                      \frac{i\gamma\cdot p-m}{p^2+m^2}\,C^{-1}.              \tag{2}
$$
The scalar equal-charge pairs vanish. Here $u_+=\phi/a$, $u_-=\bar\phi/a$, $\xi=\psi/(\sqrt2 a^{3/2})$, using the original spinor as a label. Subtract inside a Wick label using the **same finite bare mass** on the infinite lattice. The adjoint spinor is still massless. The limit has the enclosing local action, positive singlet Hilbert space, unique vacuum and four real supercharges of section 4. It is at zero renormalized interaction.

At $L^2m_N\to h\in(0,\infty)$ the answer for a common matter mass is the massless theory plus an independent spatially and temporally **constant** scalar $h^{-1}Z$. Section 5 gives its law for every compact group, including when $Z=0$. In particular for semisimple $G$ it is a full standard complex Gaussian before the factor $h^{-1}$. Keep the same internal infinite-lattice subtraction, leaving the constant unsubtracted. When it survives, the zero-energy space is no longer one-dimensional.

## 2. The flat calculation at a fixed $N$

At each fixed $N,M_N>0$, [localization (2)](localization.md) goes through with the scalar mass squared $M_N^2$ in place of $t$ and the massive matter Hessian retained. Indeed the fixed Gaussian scalar bound is the same, the only additional spinor entries are bounded constants, and the leading massless gluino and massive matter empty weights are positive at the trivial flat tuple. The dominant $\mathcal F_*$ still uses $K_0$, not the smaller $K_1$ in [coupled box](coupled_box.md) where the mass tends to zero *within* the fixed-box calculation.

Put $\mu_N=M_N/2$ in this paragraph and write $\mu=\mu_N$, $D=D_W$, $D_\mu=\mu+(1-\mu)D$. The translation-invariant symbol in the flat color frames has
$$
           D_\mu^\dagger D_\mu=\big(\mu^2+(1-\mu^2)s(p)\big)I,
                \qquad s(p)I=D^\dagger D .
$$
The full oriented Pfaffian of the free matter plus partner is $\operatorname{Pf}(C D_\mu)$ by [regulator section 4](regulator.md#4-normalization-with-interacting-squarks). It is positive on every flat tuple when $M_N>0$. For rows and columns ordered as $\psi,X_\psi$, direct multiplication of the block inverse gives the positive-exponent covariances
$$
 \begin{pmatrix}
  -(1-\mu) &-\mu\\ -\mu&D+\mu
 \end{pmatrix}D_\mu^{-1}C^{-1}.                                               \tag{3}
$$
Here and in products of blocks scalars mean multiples of the identity. In particular the summed column against the original one gives $-D_\mu^{-1}C^{-1}$, while two summed columns give $-(1-D)D_\mu^{-1} C^{-1}$. The original against original carries $1-\mu$, which cannot be dropped in a cutoff subtraction. The formula holds even at $\mu=1$ by the indicated multiplication. For the limit only sufficiently large $N$ with $0<\mu<1/2$ matter.

In the selection inequalities of Singlets let the massive target $M_N(B)$ there mean the normalized flat **functional** with these blocks and scalar symbol
$$
                   A_M(p)=4\sum_\nu\sin^2(p_\nu/2)+M_N^2 .
$$
The notation for the mass in (1) does not denote this functional. The fixed-$N$ existence argument applies for each such choice. The absolute expansion costs in that selection are unchanged, since the infinite-lattice covariance entries are bounded by integrable symbols as shown next. No uniform lower bound on the normalized probability of a particular holonomy is required in the first assertion.


## 3. Large boxes, uniformly in the shifts

Take the simultaneous color characters and angles of [holonomy section 1](holonomy.md#1-empty-weights) and $z_N=N M_N=L m_N$. The only assertion about a **normalized** flat covariance needed here is that its error from the infinite-lattice reference, on the same patch and with $j$ total physical differences, obeys
$$
 \begin{array}{c|c}
 \text{scalar pair}& C_j L^{-2-j}(1+z_N^{-2})\\
 \text{matter spinor pair}& C_j L^{-3-j}(1+z_N^{-1}).
 \end{array}                                                                 \tag{4}
$$
These hold for the summed and original spinor choices, with their own reference entries. They need no modification at a spin resonance because $M_N>0$.

Indeed near zero, $A_M\asymp(|p|+M_N)^2$ and the singular values of $D_\mu$ are comparable to $|p|+M_N$. Derivatives of order $k$ of the symbols with $j$ differences and without the powers of spacing are bounded there by $C_{jk}(|p|+M_N)^{j-b-k}$, $b=2$ for scalars, $b=1$ for spinors. This follows from the trigonometric zeros of the differences, the displayed quadratic denominators and the numerator of $D_\mu^{-1}$ of order one. Off a fixed neighborhood the symbols and all fixed derivatives are bounded. If $M_N\ge1/N$ use the Fourier alias proof of [holonomy (3)](holonomy.md#2-image-errors-without-division-by-a-zero) directly. For $M_N<1/N$ first multiply by $1-\eta(Np)$ as there. The missing reference ball is bounded as before by the massless orders. There is at most one affected grid point for each shift, bounded before dimension factors by $C_j N^{-4-j}M_N^{-b}$. Multiplication by $a^{b-4-j}$ gives (4).

Since $L^{-2}z_N^{-2}=1/(L^2 m_N)^2$, both errors tend uniformly to zero under the first hypothesis. The mixture of flat tuple probabilities is positive. Apply Wick subtraction **before** estimating the internal pair errors, as in Holonomy. On the infinite lattice substitute $ap$ for the dimensionless momentum. The physical multipliers are $a^2/A_M(ap)$ and $-a(1-\mu)D_\mu(ap)^{-1}C^{-1}/2$, tending to (2) away from zero. Their absolute bounds are $C/|p|^2$ and $C/|p|$. With fixed differences they satisfy the annular bounds in [singlets section 3](singlets.md#3-infinite-lattice-reference-and-four-space-limit) above any fixed scale larger than $\sup m_N$. Thus the same test convergence and separated-kernel argument applies. In particular, no $a^{-1}$ losses from unsubtracted internal pairs enter the normalized flat comparison. This proves the correlation statement of section 1.

## 4. Mass terms in the charge, current and positive representation

For each block retain the notation $b_\sigma=-i\sigma\sqrt2$, $\xi_\sigma=P_\sigma\xi$ and $B=\zeta_+\zeta_-^T+\zeta_-\zeta_+^T$ of [free matter](free_matter.md). The additional terms forced by the Hessian in the flat limit give
$$
 \begin{aligned}
 Q_\zeta u_\sigma&=b_\sigma\zeta^TC\xi_\sigma,\\
 Q_\zeta\xi_\sigma&= b_\sigma
       \big(P_\sigma\gamma_\mu\zeta\,\partial_\mu u_\sigma
                                      +m\zeta_\sigma u_{-\sigma}\big),\\
 j_\nu^{\rm mat}(\zeta)&=\sum_{\sigma,i} b_\sigma
       \left(\partial_\mu u_\sigma^i\,\zeta^TC\gamma_\mu\gamma_\nu\xi_{-\sigma}^i
                  +m u_\sigma^i\,\zeta^T C\gamma_\nu\xi_\sigma^i\right).
 \end{aligned}                                                               \tag{5}
$$
The matter exponent is $-\partial u_-\cdot\partial u_+-m^2 u_-^T u_+
+\xi^T C(\slashed\partial+m)\xi/2$ with the contractions over the matter modules understood. Under a compact profile $\varrho$ the mass-squared scalar variation cancels the product of the mass terms in the spin row and exponent. The remaining terms linear in $m$ are
$$
              -m\sum_\sigma b_\sigma\varrho\,
                   \partial_\nu(u_\sigma\zeta^T C\gamma_\nu\xi_\sigma)
$$
by exchanging $\sigma\leftrightarrow-\sigma$ in one term. They give precisely the second term in the current. The kinetic contribution is [free matter (1)–(2)](free_matter.md#1-matter-ward-equation). Its symmetric Fourier truncation proof works verbatim at positive mass in both columns. Alternatively use [the microscopic limit](ward_limit.md). The enclosing variation equals the ordered sum on fields and the large shell vanishes. For $m>0$ the kernels and their fixed derivatives decay exponentially there, by the scalar heat kernel
$\int_0^\infty(4\pi s)^{-2}e^{-m^2s-|x|^2/(4s)}ds$ and differentiation. Thus the global charges preserve the covariances.

By (5) and the chiral identities in [matter BV (4)](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation),
$$
          Q_\zeta^2 u_\sigma=-v\cdot\partial u_\sigma,\qquad
          Q_\zeta^2\xi=-v\cdot\partial\xi+2 B C(\slashed\partial+m)\xi .       \tag{6}
$$
For example the additional term is $2m\sum_\sigma\zeta_\sigma\zeta^T C P_{-\sigma}\xi$ since $b_\sigma b_{-\sigma}=2$. Against a spinor slot in (2) the contact is still $-2B\,\delta$. It vanishes between opposite reflection supports.

For positive reconstruction replace $|\mathbf p|$ by $\omega=\sqrt{|\mathbf p|^2+m^2}$ in the matter time Laplace transform and scalar measure of [free matter section 2](free_matter.md#2-positive-reconstruction-singlets-and-domains). The reflected spin projector in the Lebesgue momentum measure becomes
$$
       C\,\frac12\left(I+\frac{i\gamma_4\boldsymbol\gamma\cdot\mathbf p
                                      -m\gamma_4}{\omega}\right)C^{-1}.       \tag{7}
$$
The two terms in the numerator anticommute, are Hermitian, traceless and have squared sum $\omega^2 I$. This is a positive rank-two projector. It follows directly by applying $S=C\gamma_4$ to the negative-time kernel of (2). The mass piece of $Q\xi_\sigma$ obeys the same ordered reflection identity as the derivative piece since $S\bar P_\sigma S=P_{-\sigma}$ and $\bar b_\sigma=b_{-\sigma}$. The one-particle spaces, Wick Fock factors, invariant projection, common energy core and maximal adjoints of Free matter consequently give the same four-charge algebra [Maxwell (6)](maxwell.md#3-four-charges-on-a-common-dense-domain). Locality in the massive case follows from finite propagation for the Klein–Gordon commutator, with the spin commutator obtained by its Dirac numerator. For instance the former solves the wave equation with the additional mass term, zero initial value and point-supported velocity. The standard cone energy estimate integrates the nonnegative energy $|\dot f|^2+|\nabla f|^2+m^2|f|^2$ with outward flux bounded by that density. Approximation of the initial delta by compact test functions gives the support statement. No negative scalar or spin polarization is needed. The vacuum is the unique zero-energy ray by the Fock construction.


## 5. The critical constant mode for all compact groups

Take $L^2m_N\to h\in(0,\infty)$ for all the matter. Write $\mathfrak t=Z\mathfrak g$, $c=\dim\mathfrak t$, $\mathfrak z_0=\ker(\mathfrak t\to\mathfrak{so}(W))$, $p=c-\dim\mathfrak z_0$ and $n=\dim W$. Apply [coupled matrix (1)–(6)](coupled_matrix.md) to the **abelian** algebra $\mathfrak t$ with its inherited metric and this same $W$. Write $l_a$ for its isolated plane count. Use $V_0(z)=\|z\|^2$. Then $Z$ has exactly the $\mathsf Z$ law of that matrix calculation. In detail, put zero on the $l_a$ removed planes. On $E_r=(W_r)_{\mathbb C}$ the law is the scalar marginal of
$$
   \frac{1}{J_r}e^{-\|B_r z\|^2-\|z\|^2}\,dB_r\,d\gamma_{n_r}(z),
             \qquad B_r\in\mathfrak t_r^4,\qquad n_r=n-2l_a .                 \tag{8}
$$
The distributions of $Z$ and $h^{-1}Z$ are invariant under the **full** group, even if components permute central weight spaces, by the invariant formulation of the ball limit. For $n_r>0$,
$$
                   \|Z\|^2\ \sim\ \mathrm{Gamma}(n-2p,1).                     \tag{9}
$$
Indeed $B_r$ integrates to $\pi^{2(p-l_a)}\det(G_z)^{-2}$, where $G_z$ is the real Gram matrix of $X\mapsto Xz$ on $\mathfrak t_r$. This is valid almost everywhere by finiteness of the integral. Rescale the radial variable, or use the homogeneity of this determinant, to get shape $n_r-2(p-l_a)$. Finiteness forces that shape positive if $n_r>0$. If $n_r=0$ then $p=l_a$ and $Z$ is identically zero. This includes one primitive pair of a single circle. For $SU(N_c)$, $Z$ instead fills the whole matter space. For $U(N_c)$ with $N_c f>1$ defining pairs the central charge has multiplicity $N_c f$ and $p=1$. The scalar law is the ordinary radial Gaussian weighted by $\|z\|^{-4}$, with shape $2N_c f-2$.

Here is the proof on the actual sequence. Put $\delta=z_N=L m_N\to0$. All spin images in (4) vanish at least as $O(L^{-2})$. From the scalar proof of (4), only the nearest grid momentum for each angle $\theta$ can matter. Within a fixed physical patch its contribution is, uniformly in the angle,
$$
         (L^2 m_N)^{-2}\frac{\delta^2}{\delta^2+\|\theta\|^2}+o(1).           \tag{10}
$$
Indeed the phase is $e^{i\theta\cdot(x-y)/L}$ for physical $x,y$, the discrete squared momentum differs from $\|\theta\|^2/N^2$ by at most $C\|\theta\|^4/N^4$ and the factors before division by $A_M$ are $a^{-2}N^{-4}$. One can keep just this term in the whole angle box, since off the small-angle ball it is $O(L^{-2})$. A physical derivative of positive order on either end kills its limit, by the extra $O(1/L)$ per difference. Thus (10) is the covariance of a spatially constant complex Gaussian conditional on the angles, up to a uniformly vanishing error. It is uniformly bounded. All fixed Wick products on the stated domain reduce to this same conditional reading by the proof in section 3.

It remains to integrate the **true flat empty weights**. As in [holonomy section 1](holonomy.md#1-empty-weights), relative to trivial holonomy a character of spin angle $\vartheta=\theta+\pi\mathbf1$ gives a product ratio $R_s(\vartheta)$ for the spin and $R_b(\theta)$ for the scalar, now using $\mu^2+(1-\mu^2)s$ and $A_M$. Uniformly for $\delta\le1$,
$$
  R_s(\vartheta)\le C,\qquad
  R_b(\theta)\asymp \frac{\delta^2}{\delta^2+\|\theta\|^2}.
                                                                            \tag{11}
$$
Moreover as $\theta\to0$, $R_s=1+o(1)$ and the ratio of $R_b$ to the displayed fraction is $1+o(1)$, uniformly in $N$ along the sequence. To see this add $N^{-2}\eta(Np)$ to each positive symbol temporarily. The log-grid sums have uniformly bounded variation **and Lipschitz constants in the shift**. The alias proof of Holonomy works with a summable additional $|k|$ on image $k$ by using derivatives of order greater than five. Near $\theta=0$ the spin grid does not meet the modified ball. For the scalar the one modified factor contributes the ratio
$$
      \frac{\delta^2}{\delta^2+1}
       \frac{\delta^2+4N^2\sum_\nu\sin^2(\theta_\nu/(2N))+\eta(\theta)}
            {\delta^2+4N^2\sum_\nu\sin^2(\theta_\nu/(2N))}.
$$
This proves (11) and the small-angle assertion. The altered spin factor can only decrease its numerator.

At a fixed commuting tuple in $K_0^4$ use the local coordinates of its connected central torus, with coordinates $X\in\mathfrak t^4$ small. The normalized tuple volume is uniform in these coordinates by the metric calculation in Holonomy. Simultaneously diagonalize the fixed tuple and the torus. The angle increments are **exactly linear** on these lifts. Write $W_0$ for the common real fixed space at the chosen tuple, $n_0=\dim W_0$ and $c'$ for the dimension of the subalgebra of $\mathfrak t$ annihilating $W_0$. Each character off $W_0$ gives a factor at most $C\delta^2$ in (11) on a small chart. On $W_0$ put $X=\delta B$. The product of the fractions in (11) is
$$
                     \int_{(W_0)_{\mathbb C}} e^{-\|z\|^2-\|Bz\|^2}
                                                  \,d\gamma_{n_0}(z),
$$
since each character integral gives one reciprocal quadratic denominator. The scalar covariance in (10), with the overall physical factor removed, is precisely the covariance of this same integrand after its own normalization.

Hence the chart of the full flat measure, relative to the trivial empty integrand and normalized tuple volume, costs at most
$$
            C\delta^{2(n-n_0)+4(c-c')}(1+\log(1/\delta))^{l'} .
$$
Here $l'$ is the isolated plane count on $W_0$, by coupled matrix (3). The inequality (2) there with $\mathfrak k=\mathfrak g=\mathfrak t$ shows that a proper $W_0$ is negligible compared to $\delta^{4p}(\log(1/\delta))^{l_a}$. Cover the complement of a tube of the tuples trivial on $W$ by finitely many such charts. This is a fixed tuple space, independent of the number of tree links and of $N$.

In the tube itself the tuples trivial on $W$ form a union of translates of the fourfold torus with algebra $\mathfrak z_0$. Its normal directions are $\mathfrak z_0^\perp$ in $\mathfrak t$, taken four times, with constant Jacobian. Use $X=\delta B$ there. After division by the last scale the weight concentrates at $X\to0$ by the annulus estimate following coupled matrix (6), using the majorant (11). The small-angle comparison in (11) therefore gives relative error $o(1)$ in the integral, also with the bounded covariance tests from (10). Applying coupled matrix (6) to the joint Gaussian integral gives a strictly positive leading mass times the expectations in (8). This mass cancels in the single normalized division. All other limiting covariances are the ordinary infinite-lattice limits and constant in the tuple. This proves the claimed independence, including for joint invariant contractions. It also explains why retaining *only* exactly trivial holonomies before integration would give the wrong radial shape in (9).


## 6. Below threshold and the exceptional logarithmic tails

Let $A_N=L^2m_N\to0$ at common positive masses. Take a compactly supported scalar smear $u(f)$ of integral-one smooth test $f$, transported to a common frame, and test its squared norm and powers, which are gauge singlets. If $n_r>0$, already
$$
                   A_N^2\ \langle\|u(f)\|^2\rangle
                                    \longrightarrow n-2p>0 .                  \tag{12}
$$
Indeed the proof of section 5 for the empty determinants requires only $\delta\to0$. Multiplying the scalar by $A_N$ bounds its nearest-mode covariance by one up to bounded test factors. The phase in (10) and the replacement of the sine by its argument remain uniformly valid after this scaling, for arbitrarily small $M_N$. The high part is bounded on the test and vanishes after rescaling. Thus (9) applies. No estimate on an unpaired low spin propagator is required for this scalar observable.

Suppose instead that $n_r=0$ and $n>0$, so every charged plane is isolated, $p=l_a=n/2$. In this case the condition for convergence of **all** fixed elementary moments to the massless free answer, on this sequence with $A_N\to0$, is exactly
$$
                 \frac{A_N^{-2k}}{\log(1/\delta)}\longrightarrow0
                                    \qquad\text{for every }k\ge1 .             \tag{13}
$$
If it fails, at least one fixed singlet moment is unbounded on a subsequence. For example $A_N=1/\log\log L$ eventually still gives the ordinary massless answer, while $A_N=(\log L)^{-\gamma}$ for any $\gamma>0$ fails for sufficiently high moments.

To verify this, every tuple acts by independent rotation **coordinates** on the planes. Indeed it commutes with the connected center, so preserves each independent two-plane and acts there by a rotation. The central torus maps onto the product of their circles because the differential has full rank. Its Haar law therefore induces product probability Haar, unchanged by the fixed offsets from the components. Thus the flat tuple integral of the matter empty density factors into one angle integral per plane, even after imposing that the original four tuple elements commute. The component mixture was constant on each permitted product and all of them give the same induced angle law.

For one plane the character angles are $\theta,-\theta$ and the weight is the product of both ratios in (11) on these two characters. This weight is comparable from above to $(1+\|\theta\|^2/\delta^2)^{-2}$ and agrees with it to relative $o(1)$ at small angles, uniformly along the sequence. With $Y=(1+\|\theta\|^2/\delta^2)^{-1}$ its normalized moments satisfy
$$
             \mathbb E Y^k\sim
                 \frac{1}{2k(k+1)\log(1/\delta)},\qquad k\ge1 .              \tag{14}
$$
Indeed outside any fixed small ball the denominator contribution is $O(\delta^4)$, while inside the leading radial integral is $\delta^4\log(1/\delta)$ times the sphere area. With $Y^k$ in the numerator the corresponding integral after removing $\delta^4$ and the area tends to
$\int_0^\infty r^3(1+r^2)^{-2-k}dr=1/(2k(k+1))$ by domination. The small-angle comparison and then shrinking the fixed ball justify the exact denominator constant.

The nearest covariance on this plane has the scale $A_N^{-2}Y$ up to a uniformly vanishing relative error on the indicated integral-one smear. The smeared plane is a complex two-vector; the $k$th moment of the squared norm of its centered unit Gaussian is $(k+1)!$. Thus its **low-only** contribution is asymptotic to $(k-1)!/(2A_N^{2k}\log(1/\delta))$. If (13) fails at $k$, the next such moment diverges along a subsequence. The complete scalar moments on the flat comparison dominate those contributions for the full squared norm by positivity of the two covariances, for instance by conditional Jensen on the independent centered high Gaussian. One may sum over all planes to get a singlet even if a disconnected operation exchanges them. The finite diagonal replacement error goes to zero on this fixed smear and fixed power regardless of the size of its comparison value. This proves necessity.

Conversely under (13) all low scalar pairings vanish in every fixed $L^k$ of the normalized flat mixture. Use (14), the uniform upper estimate from (10) after multiplication by $A_N^2$, and the extra factor $O(L^{-1})$ per derivative. Also $A_N^{-1}=o(\log(1/\delta))$, which implies $\log(1/\delta)=O(\log L)$ by $\delta=A_N/L$. Thus $L^{-3}\delta^{-1}=1/(L^2 A_N)\to0$, enough for every spin error in (4). Apply Hölder to the finite Wick expansion, including the internal pair **differences** on separated labels. This proves sufficiency, in fact on the entire stated Wick domain. The logarithmic condition comes from rare almost-trivial scalar shifts. Dropping those shifts by a pointwise almost-everywhere statement would give an incorrect moment test.

## 7. The state space with a residual constant

At the critical scale of section 5 let $\nu$ be the probability law of $h^{-1}Z$ in (8). The positive Hilbert space on the transported invariant words is
$$
               \left(L^2(\nu)\otimes\mathcal H_{\rm free}\right)^G ,           \tag{15}
$$
with the diagonal action and the full free Fock space before taking singlets. The state is the constant function one times the Fock vacuum. On the constant part the translations and all supercharges are zero. The scalar acts as multiplication by the constant plus the usual free scalar. This gives the limiting correlations by independence, including the ordinary unshifted subtractions inside the Wick labels. Positivity follows by integrating the reflected free form for each constant. At the zero mass in this limit (5) uses only derivatives of the scalar in its spin variation and current. The constant is inert, and the resulting algebra and enclosing action are unchanged.

To see the reverse inclusion in (15), take an integral-one bump supported strictly at positive times and replace it by $R^{-4}f(x/R)$. The free scalar part of this smear has variance $O(R^{-2})$ by its massless covariance, while the constant part stays unchanged. All fixed polynomial powers separate the constants in the limit on positive-time polynomial vectors, by Wick bounds or Cauchy–Schwarz on the Gaussian slots. Hence the closure before the invariant projection contains arbitrary polynomials of the constant times free positive-time Wick vectors, using subtraction to isolate the latter. The constant law has exponential moments of a small positive multiple of the square norm by (9), so polynomials in its real coordinates are dense in $L^2(\nu)$. For example the Fourier transform of an orthogonal density has every derivative zero at the origin and extends analytically. Project onto invariant tensors as in [free matter section 2](free_matter.md). The full charges on (15) have the same common core by adjoining the constant factor and taking the compact projection.

The zero-energy subspace is $L^2(\nu)^G$ times the Fock vacuum. If $n_r>0$ then $\|Z\|^2$ has positive variance by (9), giving distinct zero-energy vectors. The corresponding singlet correlation fails clustering because its constant part has that nonzero variance arbitrarily far apart. This distinction concerns the chosen infrared order and does not establish spontaneous breaking of supersymmetry.
