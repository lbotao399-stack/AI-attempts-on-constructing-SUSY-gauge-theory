# The supercharges of the torus limit

Here we identify the four-space limit of [the compact torus theorem](torus.md) directly. There are $r$ free vector multiplets. We use no interacting reconstruction hypothesis in this section. Use the rapidly vanishing trajectory (3) of that theorem when referring to the convergence of separated local composite labels from the lattice. Use the general-rate result for the elementary field algebra.

## 1. Local transformations and the current

In (1) of [the limit theorem](torus.md), $C=-\mathrm{spinJ}\,\Gamma$. Set $G(x)=1/(4\pi^2|x|^2)$, so $-\partial^2G=\delta$. The covariances in position space are those of $F=dA$ computed with $\langle A_\mu A_\nu\rangle=\delta_{\mu\nu}G$, and $\langle\chi\chi^T\rangle=\slashed\partial G\,C^{-1}$. $A$ here is a convenient potential for the covariance. Only $F$ and $\chi$ and their local derivatives enter the positive space. Adjoints and momenta will be derived in the same Euclidean convention.

For a constant commuting spinor $\zeta$ put $\ell_\mu=\zeta^T C\gamma_\mu\chi$ and $\gamma(F)=\tfrac12\gamma^{\mu\nu}F_{\mu\nu}$. Use
$$
 \begin{aligned}
 Q_\zeta F_{\mu\nu}&=\partial_\mu\ell_\nu-\partial_\nu\ell_\mu,&
 Q_\zeta\chi&=\gamma(F)\zeta,\\
 j_\mu(\zeta)&=\sum_{i=1}^r\zeta^T C\gamma(F^i)\gamma_\mu\chi^i .
 \end{aligned}                                                              \tag{1}
$$
The rule acts on each color; the displayed current sums them. These units follow from [the bare table](bv.md#2-one-rigid-source-with-the-correct-seam) by $F_{\rm conn}=gF$, $\lambda=\sqrt2\chi$, $\zeta=\sqrt2 z$ in physical units. In particular the neutral leading overlap has kinetic term $\chi^T C\slashed\partial\chi/2$ in the exponent. The actual charge will be constructed through (2) below.

For a compactly supported smooth real profile $\rho$ use $\delta_\rho F=d(\rho\ell)$ and $\delta_\rho\chi=\rho\gamma(F)\zeta$. Then for every polynomial $A_0$ of smeared elementary fields,
$$
   \left\langle \delta_\rho A_0\right\rangle
         =-\left\langle \int d^4x\ \partial_\mu\rho(x) j_\mu(\zeta)(x)\, A_0\right\rangle .
                                                                            \tag{2}
$$
This is an equality of Gaussian distributions. Here is a proof also fixing the sign. In the logarithmic exponent $-\sum_{\mu<\nu}F_{\mu\nu}^2/2+\chi^T C\slashed\partial\chi/2$, the two variations under the integral give
$$
        -F_{\mu\nu}\partial_\mu(\rho\ell_\nu)
                     -\rho\,\zeta^T C\gamma(F)\gamma_\mu\partial_\mu\chi .
$$
Use $\gamma(F)\gamma_\mu=\gamma^{\alpha\beta\mu} F_{\alpha\beta}/2-F_{\mu\nu}\gamma_\nu$. The first-derivative terms of $\chi$ outside the three-gamma part cancel. Integration by parts in that part gives no derivative of $F$ by Bianchi. The result is exactly $\int\partial_\mu\rho\,j_\mu$. There is no field derivative of its own variation.

To justify this calculation without a formal infinite-dimensional density, first work on a torus with periodic gauge test and cut spinor test, choosing the spin profile equal to $\rho\zeta$ on a bounded patch and zero near the cuts. Truncate both free Fourier systems symmetrically. Project each variation onto the corresponding finite modes. The $F$ Gaussian is on the exact two-forms, and $d(\rho\ell)$ is exact. The spin kinetic matrix preserves its Fourier cut. Thus pairing the projected variations with the kinetic derivatives gives exactly the same displayed integral on truncated fields. The variations are off-diagonal and divergence free. Finite integration by parts proves (2) with projected variations on tests. In the limit each current contributes one field of each species with zero mutual contraction. In a word of smeared elementary fields they can only contract onto external smooth tests. The Fourier series for these convolutions and their fixed derivatives converge by rapid test decay and the integrable low-frequency bounds of [the limit theorem](torus.md#5-fourier-limits-and-separated-local-operators). This proves (2) at infinite cutoff and then volume. The same proof with Schwartz tests on four-space uses fixed compact approximations. For separated Wick labels with a plateau on each, use point splitting and the Wick argument below. This proof assumes no reflection positivity of the finite interacting collar.

Taking $\rho$ equal to one on all insertions gives global invariance. Indeed in four-space move its transition annulus to radius $R$ with $|\partial\rho|=O(R^{-1})$. The two cross covariances to the bounded insertions are $O(R^{-4})$ and $O(R^{-3})$, respectively. The integrated term is $O(R^{-4})$. In particular $Q_\zeta$ annihilates the sum of the two variations of every covariance, with the graded sign. Thus it commutes with Wick ordering, by the pairing expansion. This justifies splitting a local Wick monomial inside a constant plateau, applying (2) to the split product, subtracting the free internal pairings and taking the limit of separated Wick kernels. An enclosing shell with $\rho=1$ on the active words and zero on the other words implements (1) by a local current. The current has no self-contraction.

By [the spin identity (8)](bv.md#3-the-quadratic-antifield-is-fixed-by-the-full-spin-symbol), with $v_\mu=\zeta^T C\gamma_\mu\zeta$ and $h=\Gamma\zeta$,
$$
        Q_\zeta^2 F=-v\cdot\partial F,\qquad
        Q_\zeta^2\chi=-v\cdot\partial\chi-hh^TC\slashed\partial\chi.             \tag{3}
$$
For $F$ use $dF=0$. The last term in (3) has a delta contact against a second spinor. It cannot be dropped in a Euclidean correlation on a collision diagonal. It vanishes on the one-particle space below and hence slotwise on Wick states.

## 2. Reflection and the positive space

Let $\vartheta$ reverse Euclidean time, $\epsilon_4=-1,\ \epsilon_j=1$ for spatial $j$, and $S=C\gamma_4$. The antilinear reflection $\Theta$ reverses word order and sends
$$
 F_{\mu\nu}(x)\mapsto\epsilon_\mu\epsilon_\nu F_{\mu\nu}(\vartheta x),\qquad
                  \chi(x)\mapsto S\chi(\vartheta x).
$$
Here $S$ is real symmetric, $S^2=1$, $S\bar\gamma_\mu S=\epsilon_\mu\gamma_\mu$ and $S\overline{C\gamma_\mu}S=-\epsilon_\mu C\gamma_\mu$. The [matrix check](check_maxwell.py) uses the literal spin basis of the regulator. These relations and the antisymmetric covariance imply that Wick subtractions are reflected with reversed order. For positive-time tests define
$$
     \tilde f(\mathbf p)=\int e^{-|\mathbf p|x_4-i\mathbf p\cdot\mathbf x}f(x)\,d^4x,
              \quad \omega=|\mathbf p|,\quad \hat p=\mathbf p/\omega .
$$
Take a two-form test $f$ with antisymmetric extension to all indices and $J_\nu=-\partial_\mu f_{\mu\nu}$. Then $F(f)=A(J)$. In the reflected pairing, the time integral of the scalar propagator is $e^{-\omega(x_4+y_4)}/(2\omega)$. Spatial Fourier transformation gives the curvature norm
$$
 \int\frac{d^3p}{(2\pi)^3\,2\omega}
     \left(\|\tilde{\mathbf J}\|^2-|\tilde J_4|^2\right)
   =\int\frac{d^3p}{(2\pi)^3\,2\omega}
        \|(I-\hat p\hat p^T)\tilde{\mathbf J}\|^2 .                            \tag{4}
$$
Here $\omega\tilde J_4+i\mathbf p\cdot\tilde{\mathbf J}=0$. For a spinor test $h$ the norm is
$$
 \int\frac{d^3p}{(2\pi)^3}\,
     \tilde h^\dagger\,
        C\frac{I+i\gamma_4\boldsymbol\gamma\cdot\hat p}{2}C^{-1}\tilde h .      \tag{5}
$$
Indeed on negative time difference the derivative of the scalar kernel gives $+\omega$ times that kernel. The resulting matrix $S(\gamma_4+i\boldsymbol\gamma\cdot\hat p)C^{-1}/2$ is the displayed rank-two Hermitian projection. In particular the sign of the spin covariance is fixed by positivity. Both (4) and (5) have two polarizations for almost every nonzero momentum. The point zero has measure zero. Taking arbitrary spatial Fourier tests and one nonnegative compact time profile in $x_4>0$ gives a dense range, since its Laplace transform is strictly positive. For (4) take the $4j$ components to realize the transverse vectors times $\omega$ away from zero, then exhaust momentum by compact annuli.

Normal order each entire positive-time polynomial as a sum of Wick words. Across the reflection only cross-contractions survive on these words. Reversal of the odd order gives the determinant of the spin Gram and the even slots give the permanent of the curvature Gram. In particular lengths and species counts must agree. Therefore $\langle(\Theta A_0) A_0\rangle\ge0$, and quotient and completion give the symmetric and exterior Fock spaces on (4) and (5), with $r$ colors. Positive time displacement gives $e^{-tH}$ and spatial momentum is $\mathbf P$, the sums of $\omega,\mathbf p$ on particles. On vectors, differentiation of a field gives $-H,-iP_j$ in the corresponding total direction. The spectrum lies in $H\ge|\mathbf P|$ and only the no-particle vector has zero energy. This verifies vacuum uniqueness in this local Fock representation. Other global representations are outside this assertion.

Spatial and time continuation of the two-point kernels gives the massless positive-frequency measure and its Maxwell or Dirac numerator, with the displayed physical polarizations. Graded locality follows directly as well. The difference of the positive- and negative-frequency scalar kernels is supported on the light cone, by the radial Fourier integral of $\sin(t|\mathbf p|)/|\mathbf p|$ in three dimensions. The field (anti)commutators differentiate that difference by the two curvature derivatives or one Dirac derivative. Wick products inherit locality by point splitting on spacelike separated supports. These descriptions use the ordinary free local fields, without a physical negative-norm potential.


## 3. Four charges on a common dense domain

Write $Q_\zeta=\zeta^\alpha q_\alpha$ in the four-component basis. On elementary words (1) and the reflection matrices give, for homogeneous $A_0$,
$$
         q_\alpha\Theta A_0=(-1)^{|A_0|+1}
                          \Theta\left(\sum_\beta S_{\alpha\beta}q_\beta A_0\right).
$$
For the curvature this uses the minus in $S\overline{C\gamma_\mu}S$, and for the spinor the two reflected gamma factors. The order reversal extends the identity to products. By global invariance on $(\Theta A_0)B_0$, it follows that $q_\alpha^\dagger=\sum S_{\alpha\beta} q_\beta$ as a form identity. A null state is sent to a null state since its image is orthogonal to all these states, including itself. Thus the charges descend and kill the vacuum.

On one-particle vectors the last term of (3) gives zero by disjoint reflection supports. The global covariance identity above allows one to apply $q$ as a sum over slots of an entire Wick word. Odd terms on distinct slots anticommute. Consequently (3) gives the translation on all such vectors without imposing an equation of motion on a bare coincident product. Polarizing, and taking $Q_\alpha=q_\alpha$ on the first two indices and $Q_\alpha^\dagger$ as just computed, gives
$$
 \begin{aligned}
 \{Q_\alpha,Q_\beta\}&=\{Q_\alpha^\dagger,Q_\beta^\dagger\}=0,\\
 \{Q_\alpha,Q_\beta^\dagger\}
    &=2(\delta_{\alpha\beta}H+\sigma^k_{\alpha\beta}P_k),\qquad
                 \sigma^k=i(C\gamma_k S)_{++}.                             \tag{6}
 \end{aligned}
$$
The subscript here is the upper **two by two block**, with both Weyl indices free. In the explicit basis these matrices are $-\sigma_{\rm Pauli}^1,\sigma_{\rm Pauli}^2,-\sigma_{\rm Pauli}^3$, related to the usual ones by a common rotation. A redefinition by $1/\sqrt2$ gives the unit coefficient convention. Reflection, gamma matrices and the mixed symbol determine the factor and the sign without fitting a phase on a many-particle state.

For clarity about domains, on (4)–(5) the operations (1) act fiberwise at the same momentum by multiplication matrices. Their entries follow by replacing the derivatives by the on-shell Fourier and Laplace multipliers. Descent above, or testing arbitrary spatial momenta with the positive time profile, makes them well defined on the two polarization quotients almost everywhere. Extend as graded sums on finite particle sectors. At total energy $E$ (6) gives
$$
           \|Q_\alpha v\|^2+\|Q_\alpha^\dagger v\|^2\le4 E\|v\|^2 .
$$
Hence the sums on all sectors extend boundedly on each finite-energy cut, including unbounded particle numbers. Truncate first in energy and particle number. The resulting invariant subspace is a core of the maximal multiplication operators by graph convergence. The Hilbert adjoint identities hold on the maximal domains, by the fiber adjoint identity and exhaustion. The combinations $Q_\alpha+Q_\alpha^\dagger,\ -i(Q_\alpha-Q_\alpha^\dagger)$ are self-adjoint on their maximal domains and essentially self-adjoint on the common core. All charges preserve $\bigcap_j D(H^j)$, on which the products in (6) are defined. The semigroup and translations commute with the charges. Thus [the state BV complex (5)–(7)](physical.md#2-state-complex-and-a-bounded-contraction) applies with $a=2$, here with a single even vacuum. There is no positive energy gap in infinite volume, so the assertion about the ghost cohomology uses the closed image quotient.

## 4. What has been constructed

Along the explicit weak trajectory the compact torus regulator gives the local correlation functions just used, the current on separated observations, the positive Hilbert space, the vacuum and four supercharges. The proof of the charge is by exact evaluation of the limit and the Gaussian Ward identity. It does not commute a lattice field-dependent variation through the two limits without estimates. The bare Ward density on a fixed box can be nonzero, in particular at the spin seams. The interacting source evidence for the $SU(2)$ reconstruction is separate. The free representation here has no information about confinement, charged matter, or the missing individual interacting contact comparisons.
