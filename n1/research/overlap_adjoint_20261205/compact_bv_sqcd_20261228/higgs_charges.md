# The massive multiplets, global SUSY ghost and vacuum sectors

Use the physical limits of [Higgs fields](higgs_fields.md). We work at fixed constant $q$ on the regular D-flat cone, then reconstruct the mixed law. The case $q=0$ is [Free matter](free_matter.md) restricted to scalar derivatives. The charges commute with the projection onto simultaneous color invariants. There are no nonabelian scattering vertices in this limit.

## 1. Linearized BV with the background retained

Put $q_+=q$, $q_-=\bar q$. For the calculation introduce a gauge potential $A_\mu$ and a complex fluctuation $u_+=u$, $u_-=\bar u$, with
$$
    F=dA,\qquad X^\sigma_\mu=\partial_\mu u_\sigma+t_{A_\mu}q_\sigma,
                              \qquad D=d\mu_q u.
$$
These are the combinations of [Fields (3)](higgs_fields.md#2-limit-theorem). Use the real metric and the maps $J,H$ in (2) there. The following quadratic **exponent** is gauge degenerate,
$$
 \begin{aligned}
 S_q=\int\!d^4x\,\big\{&
   -\tfrac12\sum_{\mu<\nu}F_{\mu\nu}^2
      -\sum_\mu(X^-_\mu)^T X^+_\mu-\tfrac12 D^T D\\
    &+\tfrac12\chi^T C\slashed\partial\chi
       +\tfrac12\xi^T C\slashed\partial\xi
       +\sum_{\sigma,a,i} i\sigma\sqrt2(q_{-\sigma}^T t_a)_i
                       (\chi^a)^T C P_\sigma\xi^i\big\}.
 \end{aligned}                                                           \tag{1}
$$
Here $t_c$ denotes the infinitesimal matter action. The local gauge variation is $G(c)A=-\partial c$, $G(c)u_\sigma=t_c q_\sigma$, with all other columns inert. This also fixes $D$ by $H^T J=0$. Constant changes of color frame act simultaneously on $q$ and the columns. They remain to be averaged in section 4.

Take the commuting spinor ghost $\zeta$, $v_\mu=\zeta^T C\gamma_\mu\zeta$, $h=\Gamma\zeta$, $B_\zeta=\zeta_+\zeta_-^T+\zeta_-\zeta_+^T$, $b_\sigma=-i\sigma\sqrt2$ and $\ell_\mu^a=\zeta^T C\gamma_\mu\chi^a$. With $\xi_\sigma=P_\sigma\xi$, set
$$
 \begin{aligned}
    Q q_\sigma&=0,& Q A_\mu&=\ell_\mu,&
          Q u_\sigma&=b_\sigma\zeta^T C\xi_\sigma,\\
    Q\chi^a&=\gamma(F^a)\zeta-i h D^a,&
          Q\xi_\sigma&= b_\sigma P_\sigma\gamma_\mu\zeta\,X^\sigma_\mu .
 \end{aligned}                                                           \tag{2}
$$
In particular $QF=d\ell$, $Q X^\sigma_\mu=\partial_\mu(Q u_\sigma)+t_{\ell_\mu} q_\sigma$, $QD=d\mu_q(Qu)$ using both scalar slots. For constant ghosts $Q S_q=0$ modulo total derivatives. With an odd local ghost $c$ and odd constant translation ghost $\tau$, use
$$
 \begin{aligned}
  s f&=G(c)f+Q f+\tau\cdot\partial f,&
  s c&=\tau\cdot\partial c+v^\mu A_\mu,\qquad
       s\tau=v,\quad s\zeta=0,\\
  M_\chi&=hh^T,& M_\xi&=-2B_\zeta.
 \end{aligned}                                                           \tag{3}
$$
Then $s^2 f=0$ on $A,u_\sigma,c,\zeta,\tau$ and $s^2\Psi=-M_\Psi\partial_\Psi^L S_q$ on each spinor. In particular
$$
      S_q+\sum_f(-1)^{|f|}f^*s f+
             \tfrac12\int\!(\chi^{*T}M_\chi\chi^*
                                      +\xi^{*T}M_\xi\xi^*)             \tag{4}
$$
satisfies the classical master equation with the pairing of [Matter BV](matter_bv.md#3-on-shell-square-and-the-classical-bv-equation). The sum includes ghost antifields, one global pairing for each rigid ghost, and integrated pairings on local variables. Treat $q$ as an external constant. On the physical polarizations the gauge ghost drops out.

To prove the algebra, in [Matter BV (1)–(6)](matter_bv.md) use the exact substitution
$$
  A_{\rm conn}=g A,\quad c_{\rm conn}=g c,\quad
  u_{\rm old,\sigma}=g^{-1}q_\sigma+u_\sigma,\quad
  (\lambda,\psi)=\sqrt2(\chi,\xi),\quad z=\zeta/\sqrt2 ,
$$
with $\tau$ unchanged and no superpotential. Since $\mu(q)=0$ the supposedly singular mass source is $g\mu(g^{-1}q+u)=d\mu_q u+g\mu(u)$. All covariant derivatives and curvature prices also have finite leading expressions. None of the transformed action or transformation coefficients has a negative power of $g$. The rescalings on the conjugate antifields are inverse, yielding precisely (3). Taking the constant coefficient in these polynomial identities proves (1)–(4). In particular on $F,X,D$ the square of $Q$ is $-v\cdot\partial$. On the two spinors its remainder against a spinor transpose is
$$
       \begin{pmatrix} h h^T &0\\0&-2B_\zeta\end{pmatrix}
                          \delta(x-y)                                  \tag{5}
$$
with internal identities. Indeed $\langle(\partial_\Psi^L S_q)(x)\Psi'^T(y)\rangle=-1_{\Psi=\Psi'}\delta(x-y)$ by (4) of Fields. The off-diagonal mass terms must be included for the off-diagonal contacts to vanish. The classical equation is an algebraic statement, and (5) is a separate identity on the actual Gaussian correlations.

## 2. A local current including the massive term

For a compact real profile $\omega$ multiply each right side of (2) by $\omega$ before differentiating $A,u$ in composite slots. On any elementary joint smear $\mathcal A$ the resulting action satisfies
$$
   \langle\delta_\omega\mathcal A\rangle_q
    =-\left\langle\int \partial_\nu\omega\, j_\nu(\zeta)\,
                                                  \mathcal A\right\rangle_q,
                                                                        \tag{6}
$$
where
$$
 \begin{aligned}
 j_\nu(\zeta)=&
       \sum_a\zeta^T C[\gamma(F^a)+i\Gamma D^a]\gamma_\nu\chi^a\\
       &+\sum_{\sigma,i} b_\sigma(X_\mu^\sigma)^i\,
                         \zeta^T C\gamma_\mu\gamma_\nu\xi_{-\sigma}^i .
 \end{aligned}                                                          \tag{7}
$$
All mixed products in this current have vanishing internal contraction. In particular this is an actual limiting Wick label on separated tests.

For the local variation of (1), the $\gamma(F)$ contribution is [Maxwell (1)](maxwell.md#1-local-transformations-and-the-current). The additional gluino kinetic variation is
$$
     -i\int\omega D^a\,\zeta^T C\Gamma\gamma_\nu\partial_\nu\chi^a,
$$
giving the $+i\Gamma D$ term by integration by parts. Varying the scalar derivative gives $\sum b_\sigma X_\mu^\sigma\partial_\mu(\omega\zeta^T C\xi_{-\sigma})$, and varying the matter kinetic term gives $-\sum b_\sigma\omega X_\mu^\sigma\zeta^T C\gamma_\mu\gamma_\nu\partial_\nu\xi_{-\sigma}$. Their symmetric pieces combine, and integrating the antisymmetric piece by parts gives the second line of (7). The leftover derivative of $X$ uses $dX^\sigma=t_F q_\sigma$. It cancels the curvature variation of the mass vertex. The $D$ derivative, $X$ connection and mass-vertex gradient cancel by $\partial_\mu D=d\mu_q X_\mu$, and the undifferentiated $D$ terms cancel by the same scalar-moment relation as in [Matter BV section 2](matter_bv.md#2-why-the-interaction-fixes-the-phase). These are exactly the constant coefficients of the local computation there. This gives the stated profile sign.

To justify Gaussian integration by parts at $M>0$, take the linear slice $J^T\mathcal R u=0$ with constant Jacobian. Restore this condition after each variation by $G(c_\omega)$ with
$$
          c_\omega=-M^{-1}J^T\mathcal R(\omega Q u).
$$
The extension of the real map in this formula uses the independent variations of $u_+,u_-$. This added variation fixes (1) and every slot in (3) of Fields. On the slice the gauge field is an unconstrained massive potential, with Hessian $p^2\,1-pp^T+M$ in Lorentz and internal indices. Its covariance gives exactly the Proca block in [Fields (5)](higgs_fields.md#2-limit-theorem) after multiplication by $\sqrt M$. The remaining scalar is the direct sum of the normal massive and tangent massless fields. This proves the equivalence for those slots, including longitudinal contacts.

Use a positive mass $\epsilon$ on the tangent massless scalar for the integration by parts on a finite torus. Cut off all Fourier spaces symmetrically, and project the variations back onto them. The constant quadratic forms preserve these cutoffs. The compensated variation has zero divergence since bosons vary into spinors and conversely. The profile vanishes near all cuts. Finite Gaussian integration gives (6) with only the extra variation of the tangent mass. All current fields pair to external tests, and these convolutions and their derivatives converge by rapid Fourier decay as the cutoff and then the period tend to infinity. For fixed $q$ this also holds in the potential presentation with no transverse cutoff, since $M>0$. Finally $|p|^{-2}$ is locally integrable in four dimensions and the extra tangent term costs $\epsilon^2$. This proves (6). For $q=0$ use the exact two-form proof in Maxwell and the scalar proof in Free matter. After rewriting in terms of the retained slots the bounds from Fields (3)–(4) permit integration over $q$ by its polynomial moments.

For each fixed $q$ the massive parts decay exponentially away from the insertions and the massless differentiated scalar and spinor lines decay at least as $|x|^{-3}$. A profile equal to one on the insertions and falling to zero on a distant annulus therefore gives global invariance, by the same two-line estimate as in [Free matter](free_matter.md#1-matter-ward-equation). This argument is fiberwise. Global invariance then integrates directly without a uniform mass gap. The action on a Wick tensor is the graded sum over its slots, by invariance of the pairings. Point splitting inside constant profile regions extends the enclosing Ward identity to separated Wick labels.


## 3. Positive reconstruction

Fix $q\ne0$ on the regular cone. Reflect as in [Maxwell section 2](maxwell.md#2-reflection-and-the-positive-space), reversing word order and conjugating coefficients. Scalars are conjugated, $D$ is a real scalar, $X^\sigma_\mu$ maps to $\epsilon_\mu X^{-\sigma}_\mu$, and the spin reflection matrix is $S=C\gamma_4$. Here $\epsilon_4=-1$ and $\epsilon_j=1$ for spatial $j$. Each $B$ from Fields (5) is a real reflected vector. The constant color rotations and real bosonic changes of variables commute with this reflection. The chiral Takagi transform commutes with it as an antilinear rule, since $S\bar P_\sigma S=P_{-\sigma}$.

Use $\omega_m=(|\mathbf p|^2+m^2)^{1/2}$ in the positive-time Laplace transform of Maxwell. For $B$ of mass $m>0$ the reflected Gram has density $1/(2\omega_m)$ times
$$
 \begin{pmatrix}
        m^2 1_3+\mathbf p\mathbf p^T &-i\omega_m\mathbf p\\
        i\omega_m\mathbf p^T&|\mathbf p|^2
 \end{pmatrix}.                                                         \tag{8}
$$
This follows by applying $m^2\delta_{\mu\nu}-\partial_\mu\partial_\nu$ to the massive scalar kernel at negative time difference and reflecting its first index. The upper block is positive with eigenvalue $\omega_m^2$ in the longitudinal direction. The Schur complement vanishes. Thus (8) has rank three and gives a positive norm. The scalar $s$ of that mass has the ordinary positive density $1/(2\omega_m)$. For the real massless tangent gradients use spatial derivatives of the ordinary scalar tests to see density of their one-particle ranges away from $\mathbf p=0$, then exhaust by compact annuli. There is no point mass at zero. The real field $D$ and $X$ together with constant coefficients at this $q$ recover all of $s,B$ and the tangent gradients, and $F$ is a derivative of $B$.

For each transformed spinor the reflected Gram density, with $d^3p/(2\pi)^3$, is
$$
          C\left(\frac{1+i\gamma_4\boldsymbol\gamma\cdot\mathbf p/\omega_m
                                     -m\gamma_4/\omega_m}{2}\right)C^{-1}.
                                                                        \tag{9}
$$
Indeed the negative time derivative of the scalar kernel in the first coordinate gives the factor $+\omega_m$ in the numerator of (4) of Fields. The two Clifford terms in parentheses after the identity are Hermitian, anticommute and have squared sum one before division by two. This is a rank-two orthogonal projector including at $m=0$ off the origin. The ranges in (8)–(9) are obtained densely by positive-time smearings with a fixed positive bump and arbitrary spatial tests, by restricting first to compact momenta. As in the massless proof, Wick expansion against the reversed word gives the symmetric and exterior Fock constructions on these one-particle spaces. The single-fiber vacuum is the only zero-energy ray. The spectrum is in the forward cone. The real-time commutators are derivatives of the Pauli–Jordan distributions of the indicated masses. Each has causal support by the finite propagation speed of the Klein–Gordon equation with point-supported Cauchy data. This proves graded locality of the fields including separated Wick labels. No gauge potential with a negative norm is part of this space.

The count per mass eigenvalue of $M$ is therefore $3+1$ bosonic and $2+2$ fermionic polarizations. When $q=0$ the massless gauge and scalar calculation of [Free matter](free_matter.md#2-positive-reconstruction-singlets-and-domains) gives the other stated counts, since spatial differentiation of the scalars still has dense one-particle range.

## 4. All four charges and the vacuum multiplicity

For the spin components $Q_\zeta=\sum \zeta^\alpha q_\alpha^{\rm susy}$, the reflection relation on the physical fields is
$$
   q_\alpha^{\rm susy}\Theta\mathcal A=(-1)^{|\mathcal A|+1}
        \Theta\left(\sum_\beta S_{\alpha\beta}
                                  q_\beta^{\rm susy}\mathcal A\right).
$$
The derivative terms are as in Free matter. In the new term the two signs from conjugating $i$ and reflecting $\Gamma$ cancel. $D$ is real and its variation differentiates the scalar reflection rule with the fixed background and its conjugate. The algebraic addition $t_\ell q_\sigma$ in $Q X$ has the same vector sign as the derivative, since the $t_a$ are real. This verifies the relation directly in (2). Global invariance gives the adjoint identity on reflected forms, hence descent through null states. The contact (5) vanishes across the strictly separated reflected and original time supports. The one-particle square on those states is therefore $-v\cdot\partial$. The graded sum on Wick states cancels cross terms, giving this same square on the finite tensor domain.

Polarization as in [Maxwell (6)](maxwell.md#3-four-charges-on-a-common-dense-domain) gives, for the upper two charges and their adjoints,
$$
      \{Q_\alpha,Q_\beta\}=\{Q_\alpha^\dagger,Q_\beta^\dagger\}=0,\qquad
      \{Q_\alpha,Q_\beta^\dagger\}
          =2(\delta_{\alpha\beta}\mathsf H+\sigma^j_{\alpha\beta}\mathsf P_j),
                  \qquad \sigma^j=i(C\gamma_j S)_{++}.               \tag{10}
$$
The symbol $\mathsf H$ here denotes energy. The rows act at common energy and momentum. This follows from their covariance under time shifts and spatial translations or directly from (2), using the on-shell Laplace multipliers and (5) of Fields. In particular on the bounded total energy cut $[0,E]$ every row and adjoint has norm at most $2\sqrt E$, irrespective of $q$. Truncating particle number and total energy gives a common core as in Maxwell. The complex rows and adjoints are closed on their maximal multiplication domains, the four real combinations are self-adjoint there, and the common smooth space $\bigcap_j D(\mathsf H^j)$ is invariant. This argument also works under the direct integral below because the energy bound has no small-mass loss.

Let $\nu$ be the limiting measure of $q$ from Fields section 2, and let $\mathcal H_q$ be the preceding Fock fiber. Simultaneous color rotation of the fields and $q$ gives unitaries $\mathcal U_g(q):\mathcal H_q\to\mathcal H_{gq}$. The measured physical Hilbert space is
$$
                  \mathcal H_{\rm phys}
             =\left(\int^\oplus\mathcal H_q\,d\nu(q)\right)^G .        \tag{11}
$$
Here one can use the measurable field generated by a countable dense system of smeared Wick tensors, with measurable pairings by Fields (3)–(4). Their norms have polynomial bounds in $\|q\|$ for each fixed smearing. To see density before projection, suppose a square-integrable section is orthogonal to all such tensors multiplied by polynomials of the real coordinates of $q$. The complex measures of its pairings with each fixed tensor have finite exponential moments of every linear weight, by Cauchy–Schwarz and (2) of Large boxes. Vanishing of the polynomial moments forces their Fourier transforms to vanish by the convergent Taylor series. Hence the section vanishes almost everywhere. To use elementary words in this density argument one can take a countable dense family of ordinary products of separated-in-time smeared fields, whose fiber spans include the finite Wick tensors by subtraction at the fixed $q$. Equivalently one can use all elementary joint smears. Multiplication by $q$ uses a test of integral one inside the positive-time region.

Averaging this dense system over $G$ gives exactly invariant tensors with the same spatial tests and additional $q$ slots. The transported invariant labels of Fields realize those tensors. This proves (11) without presuming a gauge-invariant pointlike label generates every state by itself. The charges commute with the simultaneous rotations by (2), and reduce to the projected space with the common core and algebra (10). The actual vacuum vector is the constant section of the fiber vacua. All four charges kill it.

The full zero-energy subspace is
$$
                            L^2(d\nu)^G\,\Omega .                     \tag{12}
$$
It is one-dimensional for $q=0$ almost surely. In the high-flavor case with $c>0$, the Gamma statistic in [Large boxes (3)](sqcd_volume.md#1-limit-and-an-observable-with-a-closed-distribution) is a nonconstant invariant. In particular the mixed state fails clustering even for scalar singlets. Its nonzero vacuum multiplicity must be retained in the rigid-ghost complex. Applying [the bounded contraction on positive energy and the vacuum computation](physical.md#2-state-complex-and-a-bounded-contraction) with (10) gives the reduced state cohomology tensored with (12), without assuming a mass gap. Conditioning on a fixed regular orbit instead gives the singlets of the finite stabilizer in one Fock fiber and a unique vacuum. Selecting such an orbit by a change of the lattice action is a further step.


## 5. A check that resolves a current sign

The [momentum matrices](higgs.py) use real bosons $\Phi=(A,\mathcal R u)$ and ordered spin columns $\Psi=(\chi,\xi)$. Write $Q\Phi=U\Psi$, $Q\Psi=V(p)\Phi$. Use the positive bosonic Hessian $K_b$ and exponent spin Hessian $K_f$ of (1), and $J_\nu(p)$ for the bilinear coefficient of (7) with the boson first. For **independent** momenta $p,k$ the local identity requires
$$
         V(p)^T K_f(k)-K_b(-p)U=-i(p+k)_\nu J_\nu(p).
$$
In the first term the transpose is bilinear. In the second the bosonic equation is evaluated at the opposite momentum because the local variation uses the whole profile times $U\Psi$. Setting $k=-p$ would lose the coefficient of every divergence in the current, in particular the sign of its $D$ term.

[The tests](check_higgs_charges.py) use complex zero-moment backgrounds for $U(1)$ with two pairs, $SU(2)$ with three and $SU(3)$ with five. They check this independent-momenta equation, the ten symmetric spin-ghost coefficients by polarization, reflection, the spin contacts including the off-diagonal blocks, and equality of the two linear gauges on all the physical bosonic slots. They also check the massive Gram matrices and the finite half-overlap update at several momenta and masses. These are floating-point tests of finite matrices. The projection and domain conclusions use the preceding arguments.
