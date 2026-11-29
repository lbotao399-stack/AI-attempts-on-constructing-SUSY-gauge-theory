# Quantizing the untwisted BV action near the vacuum at finite volume

**Theorem.** Fix a finite periodic four-dimensional lattice, a positive gauge coupling and the [joint classical action](joint_bv.md) for pure $\mathcal N=1$, $SU(2)$ Yang–Mills. At every $\hbar>0$ there exists a quantum BV action on a neighborhood of the vacuum, with all lattice Fourier modes, gauge ghosts, antifields and both Weyl supersymmetry ghosts present. Its tree action is the joint classical action. The quantum action is analytic as a germ in the commuting variables, with the Grassmann variables retained. The construction makes a choice of quantum density on the constant sector and of a canonical coordinate transformation. Its spatial estimates depend on the lattice periods.

## 1. The nonconstant directions of the classical master equation

Include the rigid ghosts and their duals in the canonical antibracket $(\, ,\,)$. In these coordinates the full classical action $S$ obeys $(S,S)=0$. Write $Q=(S,\,\cdot\,)$, so $Q^2=0$. Take the real sine and cosine modes, or complex modes with opposite momenta paired. Write $u$ for the constant fields and antifields, including the rigid pairs, $z$ for the nonconstant fields and $z^*$ for their duals. Integer translations fix the locus $z=z^*=0$. A monomial with exactly one nonconstant entry has nonzero total momentum. Hence every derivative of $S$ in a single normal direction vanishes on this locus, for all $u$ near zero. Restriction gives a classical master action $S_{\rm res}(u)$ with the residual antibracket.

The matrix of second field derivatives $\partial_z^2 S(0)$ is invertible. For momentum $k\ne0$ in the Brillouin zone, the free continuum scalar and Dirac operators are invertible on the Bloch fiber. The stationary lattice inverse is the contact covariance plus the blocked continuum inverse. The scalar covariance is positive, the Dirac covariance has strictly positive Hermitian part from its contact, and the ghost block pairs the scalar ghost and antighost kernels. The gauge-fixed gauge kernel uses the same scalar argument for each polarization. This checks all the field directions, including ghost variables. [Free Bloch argument](joint_bv.md) · [Schur formula](joint_one_loop.md)

## 2. An analytic splitting at fixed lattice size

Replace the normal coordinates by $x=z^*$ and $y=Qz^*$. The normal derivative of $y$ in $z$ is $\partial_z^2 S$ up to the invertible canonical signs. The analytic inverse function theorem, followed by the finite Grassmann expansion, supplies coordinates $(u,x,y)$. They have $Qx=y$, $Qy=0$, and $Qu$ equals the residual differential on $u$ plus terms of degree at least two in $(x,y)$. The last assertion follows by differentiating in residual variables in the original canonical coordinates and using the absence of one-normal-leg terms.

Let $h$ be the odd vector field specified by $hy=x$, $hx=hu=0$, pairing each component with its partner. The even graded commutator $D=[Q,h]$ satisfies

$$
Dx=x,\qquad Dy=y,\qquad Du=h(Qu),\qquad [D,Q]=0 .
$$

On a sufficiently small complex coordinate ball the analytic coefficients of $Du$ are bounded in norm by $C\|(x,y)\|^2$. These estimates can also be taken coefficientwise in a finite Grassmann algebra. Under the time-$t$ flow of $-D$ the normal coordinates are exactly $e^{-t}(x,y)$. The total displacement of $u$ is at most $C\|(x,y)\|^2/2$ as long as the solution stays in the ball. Shrinking the initial ball guarantees existence for all $t\ge0$. The residual coordinates have a limit $r$ with tail bounded by $C e^{-2t}\|(x,y)\|^2/2$. Uniform convergence on smaller complex balls makes $r$ analytic and gives convergence of derivatives by Cauchy estimates. The limit restricts to the identity on the zero section. Commutation with $Q$ gives $Qr=(Q_{\rm res}u)(r)$. The coordinates $(r,x,y)$ therefore put $Q$ into the product of $Q_{\rm res}$ and $Qx=y,\ Qy=0$.

It remains to split the bracket. Let $\omega'$ be the original odd symplectic form in these coordinates. Take $\omega_0$ to be the residual canonical form plus the constant normal form obtained by evaluating the normal block of $\omega'$ at the vacuum. The tangent map at zero preserves the residual and normal splitting. Thus $\omega_0=\omega'$ there. Both forms are $Q$-invariant. For the constant normal form this follows from invariance under the linearized normal differential at zero. The pullbacks of the two forms to the residual locus agree. For the scaling $\sigma_s(r,x,y)=(r,sx,sy)$ and its normal Euler vector field $E$, set

$$
\eta=\int_0^1 \frac{\mathrm ds}{s}\,
\sigma_s^*\iota_E(\omega'-\omega_0).
$$

Radial integration gives $\mathrm d\eta=\omega'-\omega_0$. The form $\eta$ vanishes on the zero section as a covector, and is $Q$-invariant since $[Q,E]=0$. For $0\le s\le1$ the forms $\omega_s=\omega_0+s(\omega'-\omega_0)$ are all invertible on a smaller neighborhood by their common value at the vacuum. Integrate the analytic vector field $V_s$ defined by $\iota_{V_s}\omega_s=-\eta$. Its flow fixes the zero section, commutes with $Q$, and pulls $\omega'$ back to $\omega_0$ because $\partial_s\omega_s+\mathcal L_{V_s}\omega_s=0$.

After identifying the constant normal form by the original normal tangent map, the result is an analytic canonical map $T$ from the original coordinates to split coordinates, fixing the residual section. With $S_{2,\ne0}$ the nonconstant quadratic part at the vacuum,

$$
S=T^*(S_{\rm res}+S_{2,\ne0}).
$$

Indeed the two sides generate the same Hamiltonian vector field and agree at the vacuum. The construction preserves ghost degree and integer translations. The rigid ghost coordinates can be kept fixed. Their $Q$-variations depend only on rigid ghosts. The retraction therefore leaves these coordinates unchanged, and its other coordinates apart from the rigid duals are independent of those duals. The rigid duals change only by a shift. Consequently $\omega'-\omega_0$ has no differential of a rigid dual and the Moser flow also fixes the rigid ghosts.

## 3. The residual quantum density and its pullback

In the constant sector $B$ and $B^T$ preserve constant values, with the dual normalization for a constant variable given by the sum of site antifields. The fine stationary solution for constant coarse data is constant. The constant ansatz solves all fine equations once its constant equations hold, and the fine joint Hessian is invertible at the vacuum. It follows that $S_{\rm res}$ is the classical Gaussian block of the dimensionally reduced continuum BV action, including its ghost sector.

For its **quantum** lift include the constant gauge ghost $c$ and antighost $\bar c$ in the Gaussian block used for the four-dimensional action. This extends the previous reduced integral, which left $c$ as an external variable. In the constant gauge-fixed theory the nonminimal multiplier contributes $\langle b,\bar c^*\rangle-g^2\|b\|^2/2$ per site for antifield densities. Eliminating $b$ contributes $\|\bar c^*\|^2/(2g^2)$ and a field-independent Gaussian factor with the imaginary multiplier contour. The remaining constant fine action obeys the quantum master equation. Its BV Laplacian is zero by the adjoint color traces, and the additional antifield square has zero Laplacian.

Apply the canonical Gaussian shear and integrate **all** constant fine physical and ghost variables with the precisions of the joint action. For $c,\bar c$ this adds $6|\Lambda|\langle v_{\bar c}-\bar c,v_c-c\rangle$, where $|\Lambda|$ counts sites and $v$ denotes coarse fields. At the physical vacuum these odd integrations give a nonzero constant. The gluino integration has invertible mass contact and positive oriented Pfaffian. For every fixed $\hbar>0$, the gauge Gaussian and the nonnegative quartic potential control all source derivatives. In a small complex ball of commuting sources the real part of the extra quadratic gauge potential is bounded by a sufficiently small multiple of $\|A\|^2$, and the remaining source terms give at most linear growth or Grassmann polynomials. This gives local analytic dependence by dominated integration and a nonzero body at the vacuum. Fix the field-independent Gaussian normalization and take the local logarithm to define $W_{\rm res}$. BV integration by parts proves its exact quantum master equation. [Reduced integral and orientation](zero_mode_quantum.md) · [Continuum antifield couplings](https://arxiv.org/abs/hep-th/9507045)

More explicitly, set the rigid sources and antifields to zero and let $\beta=6|\Lambda|/\hbar$. The fine constant ghost action then consists only of the blocking Gaussian. With each pair oriented to give a positive integral,

$$
\int\mathrm d^3c\,\mathrm d^3\bar c\
 e^{-\beta\langle v_{\bar c}-\bar c,v_c-c\rangle}=\beta^3,\qquad
\int\mathrm d^3v_c\,\mathrm d^3v_{\bar c}\ \beta^3=0 .
$$

The first equality follows by translating each of the two odd integration variables. The second is the unsaturated constant coarse gauge ghost. Thus the logarithm near the vacuum is well-defined, and a physical partition function would still require treatment of residual gauge symmetry. For the complex-source bound, the only additional commuting terms of degree two in $A$ come from the curvature in the gluino antifield coupling. Their coefficients vanish with the sources. The constant ghost-antifield coupling to $A$ is linear. Integrating the odd variables produces a polynomial in $A$ and the sources times the bounded bosonic exponential. This proves the analytic assertion at fixed $\hbar$ also for even antifields.

Its stationary expansion has tree term $S_{\rm res}$. At real physical data near zero the nonnegative bosonic potential and the positive Gaussian confine every global minimum to $\|A-v_A\|\le\|v_A\|$ by comparison with $A=0$. The Hessian in the resulting ball is positive for small $v_A$, giving a unique nondegenerate minimum. The gluino contact and the odd $c,\bar c$ pairing are invertible there. For each fixed Taylor coefficient in the other external variables, differentiation at zero sources gives a finite sum of polynomial insertions in the same real Laplace integral. Stationary expansion with these insertions, or differentiation of the formal stationary equations with their invertible graded Hessian, gives the tree germ coefficientwise after discarding field-independent normalization. The fixed-$\hbar$ analytic claim requires no joint convergence of the loop expansion.

In Darboux coordinates let $\Delta$ be the flat BV Laplacian on functions. Its canonical version on half-densities commutes with odd symplectic coordinate changes. The normal quadratic action satisfies $(S_{2,\ne0},S_{2,\ne0})=0$ and $\Delta S_{2,\ne0}=0$. The latter is a field-independent constant of ghost degree one, hence vanishes over the ground field. The product of its Gaussian half-density with the residual quantum half-density is therefore $\Delta$-closed. Pull it back by $T$. Writing $\operatorname{Ber}(DT)$ for the superdeterminant and choosing the branch at the vacuum gives

$$
W=T^*(W_{\rm res}+S_{2,\ne0})-\frac{\hbar}{2}\log\operatorname{Ber}(DT),
\qquad
\boxed{\tfrac12(W,W)-\hbar\Delta W=0 .}
$$

This equation holds on the full finite-volume field and antifield germ at fixed $\hbar$. In particular it includes vertices with nonconstant external momenta and the rigid ghost term for translations. The half-density pullback supplies the divergence term that a classical coordinate change of the action alone can miss. [Khudaverdian, canonical operator on half-densities](https://arxiv.org/abs/math/0012256) · [Explicit Jacobian check](finite_volume_quantum_bv.py)

## 4. Dependence on lattice size and on quantum data

For equal periods $L\ge16$ in lattice units consider $k=(2\pi/L,0,0,0)$. The nonconstant scalar inverse contains the physical-image term $|\widehat\rho(k)|^2/k^2$, with $\rho$ Craig's unit-integral even weight at the origin. Every image contributes nonnegatively. Since its support has first coordinate bounded by $13/8$,

$$
\widehat\rho(k)\ge1-\tfrac12(13/8)^2(2\pi/L)^2>\tfrac12,\qquad
\|(\partial_z^2 S(0))^{-1}\|_{\rm scalar}\ge\frac{L^2}{16\pi^2}.
$$

Here the scalar bound uses the paired ghost Laplacian with its fixed normalization. The implicit change $y=Qz^*$ uses that inverse already in its linear tangent map. Extending this construction to a global measure requires control of the quantum counterterms uniformly in the periods. The positive locality rate uniform in the volume in Craig's Proposition 7.1 illustrates the additional scale control needed here. Moreover different residual quantum densities with the same tree limit yield different lifts. The choice in §3 fixes a BV completion. Matching its four-dimensional Schwinger functions and renormalized coupling to a physical gauge integral remains open. [Craig, §7.4](https://arxiv.org/html/2610.09093v1#S7.SS4) · [Four-dimensional one-loop normalization](joint_one_loop.md)
