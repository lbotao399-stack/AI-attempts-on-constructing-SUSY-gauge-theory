# Extended supersymmetry of the free Cartan limits

Use one adjoint or the three-adjoint commutator example of [Cubic reduction](higgs_cubic.md), with a regular element of a connected compact group. Take the selected light four-space limits there and in [Residual limits section 2](higgs_reduction_limits.md). Their light theories carry respectively eight or sixteen real supercharges, obtained from local currents. We give the translation algebra on the physical space, the Euclidean contact and a finite-mode quantum BV prescription. These are results for the **free limits**. There is no interacting extended-SYM existence assumption in this argument.

## 1. Local fields and currents

Work first with one Cartan generator. The full expressions are diagonal sums over an orthonormal Cartan basis for the inherited metric. Use the free scalar and spinor normalization of [Singlets (2)](singlets.md), the real Maxwell curvature and the spin and ghost coordinates of [Clifford](extended_clifford.md). In the sixteen-component case use all of
$$
         B_A=(A_\mu,X_I),\qquad \Psi=(\Psi^0,\Psi^1,\Psi^2,\Psi^3).
$$
Use the closed restriction to slots $0,1$ and $X^{01},X^{23}$ in the eight-component case. The curvature has $F_{\mu\nu}=dA$, $F_{\mu I}=\partial_\mu X_I$ and $F_{IJ}=0$. The potential $A$ is used only to write exact two-forms and the formal gauge action. The physical generators are $F_{\mu\nu}, X_I,\Psi$ and their derivatives. In the free limits $A$ can be represented in covariance calculations by $\delta_{\mu\nu}G$, with $G(x)=1/(4\pi^2|x|^2)$. The scalar covariance in these coordinates is $g_{IJ}G$ since $X^{0i}=\phi_i/\sqrt2$; the spinor covariance is $\slashed\partial G\,C^{-1}$ on every flavor.

For a commuting constant $z$ let $T_A,V^A,M$ be Clifford (2). The odd action and current are
$$
 \begin{aligned}
   Q_z B_A&=T_A\Psi,\qquad
   Q_z\Psi=\tfrac12 t^{AB}z F_{AB},\\
   j^\mu(z)&=-\tfrac12\sum_{\rm Cartan} F_{AB}\,
                                  z^T(t^{AB})^T\sigma^\mu\Psi .     \tag{1}
 \end{aligned}
$$
On curvature apply $d$ to the variation of $A$. For the first ghost this current is [Maxwell (1)](maxwell.md) plus [Free matter (1)](free_matter.md). In particular $t^{\mu I}$ and the conjugate scalar order in $X$ matter for the relative phase.

With a smooth compact profile $\rho$ multiply the two variations of $B_A,\Psi$ by $\rho$, **before** the exterior derivative on the gauge field. For any product $O$ of smeared elementary fields,
$$
                    \langle Q_{\rho,z}O\rangle=
      -\left\langle \int(\partial_\mu\rho)\, j^\mu(z)\,d^4x\, O\right\rangle .
                                                                    \tag{2}
$$
The boson variation contributes $-F^{\mu B}(\partial_\mu\rho)T_B\Psi$ and the ordinary derivative of $\Psi$. The latter cancels against the one-gamma term of the spin variation as in [Classical section 2](extended_classical.md). Integrating the antisymmetric triple term by parts kills the differentiated $F$ by the extended abelian Bianchi identity. Its profile derivative gives precisely the rest of (1). This calculation can be done in finite Fourier modes, projecting the variations onto the retained spaces and working on exact two-forms as in Maxwell section 1. Keep a positive scalar mass until after the infinite-volume integrals if the zero mode is present, as in Free matter section 1. Alternatively remove the scalar zero modes and use common periodic cutoffs as in section 4. The linear changes are off diagonal and have zero divergence. Each current has one boson and one fermion with no mutual contraction. Pairing with the other smooth tests passes to the continuum by the integrable low-frequency estimates for each free field.

Send the transition annulus of a constant plateau to infinity. The two lines joining the current to a bounded region are at worst $O(R^{-3})$ each since the scalar is differentiated and a spinor line has this decay. With $|\partial\rho|=O(R^{-1})$ this gives $O(R^{-3})$ after integration. Hence $Q_z$ preserves the joint Gaussian covariance in the graded sense. It commutes with Wick ordering. The plateau proof by splitting local Wick products and subtracting their internal pairings now gives the enclosing action on separated Wick labels. Each current and these products use only fixed linear combinations and derivatives of the light fields in the selected limits.

## 2. Translations and the equation contact

Clifford (4) gives a polynomial identity in all the ghost coordinates:
$$
 \begin{aligned}
     Q_z^2 B_A&=-V^\nu\partial_\nu B_A+\partial_A(V^C B_C),\\
     Q_z^2 F_{\mu\nu}&=-V^\alpha\partial_\alpha F_{\mu\nu},\\
     Q_z^2\Psi&=-V^\mu\partial_\mu\Psi-M(z)\sigma^\mu\partial_\mu\Psi .
 \end{aligned}                                                     \tag{3}
$$
The gradient in the first line vanishes identically for the internal index and disappears upon taking the curl on the others. For an elementary spinor insertion at $y$, the second term of the last line paired against $\Psi(y)^T$ gives
$$
                             M(z)\,\delta(x-y).                    \tag{4}
$$
This follows from $C\slashed\partial(\slashed\partial G\,C^{-1})=-\delta I$. In particular the contact includes the mixed spinor components of $M$ even when there is no translation. It must be kept on a Euclidean coincidence diagonal.

## 3. Physical charge algebra

Use the positive Fock space of Maxwell and Free matter. All the Cartan letters here are neutral under the stabilizer. The Weyl components are independent in the complex Euclidean formulas, with adjoint given by the reversing reflection using $S=C\gamma_4$ on spinors and $*$ on $X$. There is no Weyl-group projection from the selected orbit: a choice of representative $w$ in its normal slice leaves the centralizer, which at regular $w$ is the torus. Relabeling the representative by a Weyl transformation relabels these generators isometrically.

Let $q^a_\alpha$ be the coefficient of a component of $z^a$. The reflection identity on homogeneous physical words is
$$
               q^a_\alpha\Theta O=(-1)^{|O|+1}
                       \Theta\left(\sum_\beta S_{\alpha\beta}
                                                            q^a_\beta O\right).
$$
For example, on the potential and scalar coordinates put $P_B=\operatorname{diag}(1,1,1,-1,*)$, $P_F=I_4\otimes S$ and write $Q_z\Psi=R^\mu(z)\partial_\mu B$. Then $P_BT(z)=-\overline{T(P_F\bar z)}P_F$ and $P_F R^\mu(z)=\epsilon_\mu\overline{R^\mu(P_F\bar z)}P_B$ with $\epsilon_4=-1$ and $\epsilon_i=1$. These identities follow directly from (1) of Clifford and are checked on every ghost coordinate by [the symbol test](check_extended_abelian.py). Exterior differentiation and the odd product rule give the displayed identity. Global covariance invariance therefore makes the rows adjoints on the reflected form and carries null vectors to null vectors.

On one-particle tests the contact (4) has opposite supports and vanishes. Apply (3) there, polarize all the ghosts and use the odd sum over Wick slots. The cross-slot terms cancel, including on different flavors and Cartan generators. In the upper two-component notation of [Maxwell (6)](maxwell.md) the result on the common core is
$$
 \begin{aligned}
   \{Q^a_\alpha,Q^b_\beta\}&=0,\qquad
   \{(Q^a_\alpha)^\dagger,(Q^b_\beta)^\dagger\}=0,\\
   \{Q^a_\alpha,(Q^b_\beta)^\dagger\}
      &= 2\delta^{ab}\left(\delta_{\alpha\beta}H+
                             \sigma^k_{{\rm phys},\alpha\beta}P_k\right),
           \qquad \sigma^k_{\rm phys}=i(C\gamma_k S)_{++}.           \tag{5}
 \end{aligned}
$$
Here $a,b$ range over two or four values. The potentially internal vector in (3) has produced **no central term on this neutral local Hilbert space**. Charged soliton sectors and surface charges are outside this statement.

The actions of (1) on the one-particle polarizations at the same momentum are finite matrices. On each finite particle sector use their graded sums, with norm on total energy at most $2\sqrt E$ for each component by (5) and the forward cone. Momentum multiplication gives closed extensions with the indicated mutually adjoint maximal domains. Joint truncations of particle number and total energy are a common core, by approximation in each graph norm. Hermitian real combinations are self-adjoint there after closure; the smooth energy domain is invariant. These are the same multiplication and energy arguments as Maxwell section 3. The vacuum is annihilated by all of them and the only zero-energy ray is the Fock vacuum.

One cohomological consequence is useful. Let $q$ be a nonzero complex linear combination of the Weyl rows and adjoint rows with $q^2=0$ on this physical space, for example a direction with $V^\mu=0$. Then its **reduced Hilbert cohomology**, kernel modulo closure of image, is the vacuum line. Indeed (5) gives $\{q,q^\dagger\}=2(aH+\mathbf b\cdot\mathbf P)$ with $a>0$ and $|\mathbf b|\le a$, by the two-by-two Pauli bound for each coefficient vector. At equality an extra zero could only occur on a single momentum ray. In every nonvacuum finite particle sector that requires every massless momentum to lie on that ray, a null set for the product measures. Cut to energies at most $j$, particle number at most $j$, and $\{q,q^\dagger\}\ge j^{-1}$. On these commuting cuts $q^\dagger/\{q,q^\dagger\}$ is a contracting homotopy. Exhaustion gives precisely the closure assertion. No statement about the cohomology of local holomorphic jets follows from that closure.

## 4. A finite-mode QME with all the global ghosts

For a source realization take a four-torus and retain a common finite inversion-symmetric set of nonzero Fourier modes of all the free fields, including the potential and a gauge ghost $c$. Here the spin structure of this **auxiliary free source calculation** is periodic. Keep the constant $z,\tau$ and their own canonical antifields. Use one copy of $c$ per Cartan generator and
$$
 \begin{aligned}
      s B_A&=-\partial_A c+T_A\Psi+\tau^\mu\partial_\mu B_A,\\
      s\Psi&=\tfrac12t^{AB}z F_{AB}+\tau^\mu\partial_\mu\Psi,\\
      s c&=\tau^\mu\partial_\mu c+V^A B_A,\qquad
                      s\tau^\mu=V^\mu,\quad s z=0 .
 \end{aligned}
$$
Here $s$ preserves the retained mode spaces. Use the free exponent (1) of Classical, its linear antifield lift, and its quadratic term (8) with $M$ from (2) of Clifford. On the finite coordinate algebra the resulting $S$ satisfies
$$
                \Delta e^S=0,\qquad
                     \big((S,-)+\Delta\big)^2=0 .                  \tag{6}
$$
In fact (3) gives the canceling spin equation, and $V^AT_A=0$ gives the ghost square. The remaining bracket is zero by $T_A M=0$ and integration by parts of the common translations. The supertrace consists only of translation traces, zero by inversion of the retained momenta. The quadratic term is constant in the principal variables and independent of ghost antifields. This proves (6) in ordinary finite-dimensional BV coordinates. No division by the volume of the longitudinal kernel or integration of formal ghosts is made. Physical Gaussian expectations use the curl or, equivalently, the transverse covariance. The contact (4) in finite modes uses the common Fourier projection kernel; the removed constant contributes a term proportional to the inverse volume, vanishing in the distributional limit.

This auxiliary realization verifies the free source algebra. The microscopic origin of the physical correlations uses the AP boxes, the large-orbit and weak-coupling choices, and the scalar prescriptions of the linked results. The relation of the **large-background ghost lift** to the surviving gauge row is a separate issue treated in [the central gauge term](extended_reduction.md).
