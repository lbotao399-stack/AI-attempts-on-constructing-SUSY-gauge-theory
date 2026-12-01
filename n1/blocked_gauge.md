# A positive local gauge partner for the cell-blocked gluino

The link variation in §6 of the [cell-blocked construction](blocked_gluino.md) already solves the on-shell three-gluino test. This calculation supplies its missing free gauge action and companion gluino variation. It retains that link variation for arbitrary fields, as well as the same gauge-dependent fermion operator and its one-link vertex. The construction uses continuum blocking, as in [Bietenholz and Wiese, *Perfect Lattice Actions for Quarks and Gluons*](https://arxiv.org/abs/hep-lat/9510026), with an additional gauge-compatible block and an explicit field-equation correction.

This is the covariance-based construction. The subsequently integrated
[filtered-reconstruction gauge action](gauge_block.md) supplies a different
gauge Hessian for the same gluino data. Its formulas and those below refer
to their respective Hessians.

**Proposition.** Assume the smooth, finite-range, translation-covariant reconstruction at the trivial connection used in §§4–6 of the cell-blocked construction. Assume it is real in real adjoint coordinates, preserves flatness of pure-gauge link families, and has the normalization $\mathrm d\nabla^0(0)=\mathbf1$. There is a translation-invariant, exponentially local quadratic gauge Hessian $H_g$, positive on the real momentum torus with exactly the gauge line as its kernel away from zero. There is an exponentially local linear gluino variation $R$ such that, for the existing link-variation row $B_F$,

$$
D(k)R(k)=B_F(k)H_g(k),\qquad R(k)q(k)=0.
$$

Its continuum quadratic term is the Maxwell term, and its first-order gluino transformation is the continuum field-strength transformation. The blocking contact term below is $\tfrac12\mathbf1$, the same dimensionless width used for the gluino; no field or kinetic-term normalization is changed.

## 1. Conventions and reconstruction of a gauge parameter

Use the existing unit lattice spacing, link base-site convention, and $q_\mu(k)=e^{\mathrm i k_\mu}-1$. Lattice momentum $k$ is periodic; continuum momentum $p$ need not lie in a Brillouin zone. Write $p^2=p\cdot p$, without complex conjugation when $p$ is complex. A superscript $T$ is the matrix transpose; $M(-p)^T$ specifies the analytic continuation of the real-momentum adjoint of a real kernel. All direction matrices have four rows and four columns. Adjoint-color identity factors are implicit throughout this free calculation.

Write $J(p)=\mathrm d\nabla^0(p)$ for the Fourier transform of the linearized reconstructed connection, and retain the existing continuum-to-link multiplier

$$
E(p)=\big[J(-p)^TJ(p)+p^2\mathbf1\big]^{-1},\qquad
F(p)=E(p)J(-p)^T.
$$

Here $E$ only names the inverse already present in the definition of $F$. The finite support and smoothness of the single-link reconstruction make $J$ entire and rapidly decreasing as $\operatorname{Re}p$ tends to infinity on each bounded imaginary strip. Reality gives $J(-p)=\overline{J(p)}$ for real $p$.

In the gauge-measure convention $sU_{xy}=U_{xy}c_y-c_xU_{xy}$, the log-link tangent changes by $q c$. Its reconstructed connection has zero linearized curvature, because the corresponding link family is pure gauge. Thus

$$
p_\mu[J(p)q(p)]_\nu-p_\nu[J(p)q(p)]_\mu=0.
$$

Initially this holds at real momenta, and it holds for all complex momenta by holomorphy. For fixed $\mu$, set $p_\mu=0$ and choose another nonzero component $p_\nu$. The identity implies $[Jq]_\mu=0$ on that hyperplane. Holomorphic division by the single coordinate is explicit:

$$
[J(p)q(p)]_\mu
=p_\mu\int_0^1
\big(\partial_{p_\mu}[Jq]_\mu\big)
(p_1,\ldots,s p_\mu,\ldots,p_4)\,\mathrm ds.
$$

In the integrand the derivative means the derivative of $[Jq]_\mu$ with respect to its $\mu$-th argument, evaluated at the displayed point. The quotients for different $\mu$ coincide on their overlaps by the curvature identity, and therefore everywhere. This defines one entire scalar $t(p)$ with

$$
J(p)q(p)=\mathrm i p\,t(p),\qquad t(0)=1,
\qquad t(-p)=\overline{t(p)}\quad(p\text{ real}).
$$

The value at zero follows from $J(0)=\mathbf1$ and $\partial_{p_\nu}q_\mu(0)=\mathrm i\delta_{\mu\nu}$. At large real momentum, divide by a component whose absolute real part is maximal. The rapid decrease of $Jq$ then proves rapid decrease of $t$, uniformly on bounded imaginary strips. This establishes the scalar gauge-parameter property needed below directly from the stated reconstruction assumptions.

## 2. A gauge-compatible auxiliary vector block

Define the scalar $b_0$, the four-component column $V$, and the direction matrix $Q$ by

$$
b_0(p)=\frac{t(-p)}{t(-p)t(p)+p^2},\qquad
V(p)=\frac{q(p)b_0(p)-F(p)\mathrm i p}{p^2},\qquad
Q(p)=F(p)+V(p)(-\mathrm i p)^T.
$$

The symbol $Q(p)$ in this calculation is this auxiliary vector blocking matrix. Its gauge-chain identity is

$$
Q(p)\mathrm i p
=F(p)\mathrm i p
+V(p)(-\mathrm i p)^T\mathrm i p
=F(p)\mathrm i p+p^2V(p)
=q(p)b_0(p).
$$

The displayed quotient defining $V$ has a removable singularity on the small complex null cone. Indeed

$$
F(p)\mathrm i p
=\frac{E(p)J(-p)^TJ(p)q(p)}{t(p)}
=\frac{q(p)-p^2E(p)q(p)}{t(p)},
$$

$$
b_0(p)-\frac1{t(p)}
=-\frac{p^2}{t(p)[t(-p)t(p)+p^2]},
$$

and therefore, in a neighborhood where $t\ne0$,

$$
V(p)=\frac{E(p)q(p)-q(p)/[t(-p)t(p)+p^2]}{t(p)}.
$$

Every denominator in this last expression is nonzero at zero. It proves holomorphy through $p^2=0$, and gives $V(0)=0$, $Q(0)=\mathbf1$.

For real $p\ne0$, the matrix $J(p)^\dagger J(p)+p^2\mathbf1$ and the scalar $|t(p)|^2+p^2$ are strictly positive. At zero they equal $\mathbf1$ and one. At large $|\operatorname{Re}p|$, the $p^2$ terms dominate uniformly for bounded imaginary parts; on the remaining compact region their inverses persist on a sufficiently small complex strip. In that strip, a zero of $p^2$ has $|\operatorname{Re}p|=|\operatorname{Im}p|$, so any such zero lies in the neighborhood covered by the explicit cancellation above after the strip is narrowed. The original quotient for $V$ consequently proves rapid decrease outside that neighborhood, and its regular expression proves boundedness inside it. Thus $Q,V,b_0$ are holomorphic on one nonzero strip, rapidly decreasing on its smaller shifted real contours, and satisfy the appropriate reality identities. Fourier contour shifts give exponentially decaying continuum kernels.

## 3. Positive periodic gauge Hessian

For $l\in\mathbb Z^4$, write $p_l=k+2\pi l$. Define the direction-space covariance

$$
G(k)=\tfrac12\mathbf1+
\sum_{l\in\mathbb Z^4}
\frac{Q(p_l)Q(-p_l)^T}{p_l^2}.
$$

For nonzero real lattice momentum this sum converges absolutely. It is positive definite, since each summand is positive semidefinite and the contact term is $\tfrac12\mathbf1$. Reindexing $l$ proves periodicity. On this real punctured torus define

$$
H_g(k)=G(k)^{-1}
-G(k)^{-1}q(k)
\big[q(-k)^TG(k)^{-1}q(k)\big]^{-1}
q(-k)^TG(k)^{-1}.
$$

Its denominator is positive because $q(k)\ne0$. Direct multiplication gives $H_gq=0$. For any complex link polarization $A$ at real $k$,

$$
A^\dagger H_gA
=\|G^{-1/2}A\|^2
-\frac{|q^\dagger G^{-1}A|^2}{q^\dagger G^{-1}q}\ge0.
$$

Cauchy–Schwarz is saturated exactly when $G^{-1/2}A$ is a multiple of $G^{-1/2}q$, or equivalently $A\in\mathbb Cq$. This proves the asserted kernel. The opposite-momentum transpose of $G$ equals $G$; the same property follows for $H_g$.

To prove locality, its quartic denominator at the origin must be canceled explicitly. In a small neighborhood set $p=k$ and separate the zero image:

$$
G_{\rm reg}(p)=\tfrac12\mathbf1+
\sum_{l\ne0}\frac{Q(p+2\pi l)Q(-p-2\pi l)^T}{(p+2\pi l)^2},
$$

$$
W(p)=Q(p)Q(-p)^T,\qquad
T(p)=W(p)+p^2G_{\rm reg}(p),\qquad
G(p)=\frac{T(p)}{p^2}.
$$

These regular matrices are holomorphic; $W(0)=T(0)=\mathbf1$. The gauge-chain identity and its opposite-momentum transpose give

$$
Q(p)^{-1}q(p)=\frac{\mathrm i p}{b_0(p)},\qquad
q(-p)^TQ(-p)^{-T}=\frac{-\mathrm i p^T}{b_0(-p)},
$$

$$
q(-p)^TW(p)^{-1}q(p)=\frac{p^2}{b_0(p)b_0(-p)}.
$$

The exact inverse identity

$$
T^{-1}=W^{-1}-p^2W^{-1}G_{\rm reg}T^{-1}
$$

therefore yields

$$
q(-p)^TT^{-1}q(p)=p^2v(p),
$$

$$
v(p)=\frac1{b_0(p)b_0(-p)}
-q(-p)^TW^{-1}G_{\rm reg}T^{-1}q(p),\qquad v(0)=1.
$$

Since $G^{-1}=p^2T^{-1}$, the original denominator is $p^4v(p)$, and its numerator has the same two powers of $p^2$. The regular formula is

$$
H_g(p)=p^2T^{-1}
-\frac{T^{-1}q(p)q(-p)^TT^{-1}}{v(p)}.
$$

This gives the holomorphic extension at the entire small null cone and sets $H_g(0)=0$. At every other real torus point the original covariance formula has no singular denominator. Absolute convergence on nearby complex neighborhoods and compactness supply a common periodic complex strip. On smaller closed strips the entries are bounded, so their Fourier coefficients decay exponentially. Moreover,

$$
H_g(0)=0,\qquad
\left.\frac{\mathrm d}{\mathrm ds}H_g(sk)\right|_{s=0}=0,\qquad
\left.\frac{\mathrm d^2}{\mathrm ds^2}H_g(sk)\right|_{s=0}
=2\big[k^2\mathbf1-kk^T\big].
$$

These identities fix the continuum kinetic term without a rescaling.

## 4. The original Majorana link variation

Retain the Euclidean Majorana conventions $C^T=-C$ and $\gamma_\mu^T=-C\gamma_\mu C^{-1}$. The same free cell-blocked Dirac matrix obeys

$$
[CD(k)]^T=-CD(-k).
$$

The stationary gluino lift at reciprocal image $p_l$, when the displayed inverse exists, is

$$
\psi_l(k)=[\mathrm i\gamma\cdot p_l]^{-1}\Pi(p_l)D(k)\chi(k).
$$

It extends through the physical zero by the Schur-complement construction. The opposite-momentum transpose of the lift converts its Majorana row into

$$
\psi_{-l}(-k)^TC
=\chi(-k)^TCD(k)\Pi(p_l)[\mathrm i\gamma\cdot p_l]^{-1},
$$

where $\psi_{-l}(-k)$ is the column at continuum momentum $-p_l$. Consequently the existing $F$-convolution and sampling prescription is exactly

$$
\delta_\xi A_\mu(-k)=-\chi(-k)^TC(B_F)_\mu(k)\xi,
$$

$$
(B_F)_\mu(k)=D(k)\sum_{l\in\mathbb Z^4}
\Pi(p_l)[\mathrm i\gamma\cdot p_l]^{-1}
\sum_{\rho=1}^4\gamma_\rho F_{\mu\rho}(-p_l).
$$

For clarity, $B_F$ is a row of four spin matrices, not a direction matrix. Define the temporary row $B_Q$ by the same displayed formula with $F$ replaced by $Q$, and define the spin-scalar row

$$
Y_\mu(k)=\sum_{l\in\mathbb Z^4}\Pi(p_l)V_\mu(-p_l)\mathbf1_{\rm spin}.
$$

Since

$$
Q_{\mu\rho}(-p_l)-F_{\mu\rho}(-p_l)
=V_\mu(-p_l)\,\mathrm i(p_l)_\rho,
$$

one obtains the exact off-shell equality

$$
\begin{aligned}
(B_Q-B_F)_\mu
&=D\sum_l\Pi(p_l)[\mathrm i\gamma\cdot p_l]^{-1}
V_\mu(-p_l)\,\mathrm i\gamma\cdot p_l\\
&=D\sum_l\Pi(p_l)V_\mu(-p_l)\mathbf1_{\rm spin}
=DY_\mu.
\end{aligned}
$$

All image sums here converge on smaller strips. In the zero image the free factorization from §1 of the blocked construction gives

$$
D(p)[\mathrm i\gamma\cdot p]^{-1}
=\big[\Pi(p)^2\mathbf1+(\mathrm i\gamma\cdot p)R(p)\big]^{-1},
$$

where $R(p)$ on the right is the regular part of the free fermion propagator defined there. It is not a transformation row. The bracket equals $\mathbf1$ at zero, proving removability of this apparent fermion pole. In particular $(B_F)_\mu(0)=\gamma_\mu$. The equality $B_Q-B_F=DY$ thus holds also on the complex characteristic set by holomorphic continuation.

## 5. Companion gluino variation and the exact free Ward equation

Write the continuum field-strength transformation row as

$$
(R_{\rm cont})_\mu(p)=-\frac{\mathrm i}{2}
[\gamma\cdot p,\gamma_\mu].
$$

The Clifford anticommutator gives

$$
\sum_\mu(R_{\rm cont})_\mu p_\mu
=-\frac{\mathrm i}{2}[\gamma\cdot p,\gamma\cdot p]=0,
$$

$$
\begin{aligned}
(\mathrm i\gamma\cdot p)(R_{\rm cont})_\mu
&=\tfrac12\big[p^2\gamma_\mu
-(\gamma\cdot p)\gamma_\mu(\gamma\cdot p)\big]\\
&=\tfrac12\big[p^2\gamma_\mu
-2p_\mu\gamma\cdot p+p^2\gamma_\mu\big]\\
&=p^2\gamma_\mu-p_\mu\gamma\cdot p.
\end{aligned}
$$

Define the temporary gluino row by the full image sum

$$
(R_Q)_\nu(k)=\sum_{l\in\mathbb Z^4}\Pi(p_l)
\sum_{\rho=1}^4(R_{\rm cont})_\rho(p_l)
\frac{[Q(-p_l)^TH_g(k)]_{\rho\nu}}{p_l^2}.
$$

The source in each image is transverse. Indeed the opposite-momentum gauge chain gives

$$
p_l^TQ(-p_l)^TH_g
=\mathrm i b_0(-p_l)q(-k)^TH_g=0.
$$

Apply the Clifford identity image by image at nonzero real $k$:

$$
\begin{aligned}
D(R_Q)_\nu
&=D\sum_l\Pi(p_l)[\mathrm i\gamma\cdot p_l]^{-1}
\sum_\rho
\left[\gamma_\rho-
\frac{(p_l)_\rho\gamma\cdot p_l}{p_l^2}\right]
[Q(-p_l)^TH_g]_{\rho\nu}\\
&=D\sum_l\Pi(p_l)[\mathrm i\gamma\cdot p_l]^{-1}
\sum_{\mu,\rho}\gamma_\rho Q_{\mu\rho}(-p_l)(H_g)_{\mu\nu}\\
&=(B_QH_g)_\nu.
\end{aligned}
$$

The required transformation row, paired with the original $F$-based variation, is

$$
R=R_Q-YH_g.
$$

It obeys

$$
DR=DR_Q-DYH_g=(B_Q-DY)H_g=B_FH_g,
\qquad Rq=R_Qq-YH_gq=0.
$$

These equations extend to the origin and the nearby complex characteristic set by the locality proof in the next section. With

$$
S_2=\tfrac12 A^TH_gA+\tfrac12\chi^TCD\chi,\qquad
\delta_\xi\chi(k)=R(k)A(k)\xi,
$$

and the original $\delta_\xi A$, the two Majorana variations coincide and cancel their factor $\tfrac12$. Reordering the odd constant parameter and gluino as in the [free Ward convention](ward_vertices.md) gives

$$
\delta_\xi S_2
=\sum_k\chi(-k)^TC\big[DR-B_FH_g\big]A(k)\xi=0.
$$

The sum denotes the finite-volume Fourier pairing; on the infinite lattice it is the corresponding Brillouin-zone integral. Gauge shifts cause no gluino variation because $Rq=0$.

## 6. Locality of the companion: cancellation of the longitudinal pole

The formula for $R_Q$ uses a field-strength lift. Its locality does not require a local gauge-fixed potential lift. The nonzero reciprocal images are holomorphic near zero and converge uniformly there; only the zero-image expression needs examination:

$$
\Pi(p)R_{\rm cont}(p)Q(-p)^T\frac{H_g(p)}{p^2}.
$$

Use $W,T,G_{\rm reg},v$ from §3. The gauge chain gives

$$
Q(-p)^TW^{-1}q=Q(p)^{-1}q=\frac{\mathrm i p}{b_0(p)},
\qquad
R_{\rm cont}(p)Q(-p)^TW^{-1}q=0.
$$

The inverse identity then yields the exact divisibility

$$
\begin{aligned}
R_{\rm cont}Q(-p)^TT^{-1}q
&=R_{\rm cont}Q(-p)^TW^{-1}q
-p^2R_{\rm cont}Q(-p)^TW^{-1}G_{\rm reg}T^{-1}q\\
&=-p^2R_{\rm cont}Q(p)^{-1}G_{\rm reg}T^{-1}q.
\end{aligned}
$$

Insert the regular formula for $H_g$. The zero-image contribution becomes

$$
\begin{aligned}
&\Pi(p)R_{\rm cont}(p)Q(-p)^TT^{-1}\\
&\quad+\Pi(p)R_{\rm cont}(p)Q(p)^{-1}G_{\rm reg}T^{-1}q(p)
\frac{q(-p)^TT^{-1}}{v(p)}.
\end{aligned}
$$

All matrices inverted here equal invertible matrices at zero; no $1/p^2$ remains. This proves holomorphy even at intersections with the fermion characteristic set. Away from zero on the real torus, every continuum denominator $p_l^2$ is nonzero. Rapid decrease of $Q$ makes the sums and their derivatives uniformly convergent on nearby complex neighborhoods. Compactness and reindexing therefore provide a periodic complex strip for $R_Q$. The same holds for $Y$, and multiplication by the already local $H_g$ proves it for $R$.

On smaller closed strips these symbols are bounded. Shifting each Fourier contour gives constants $C_*>0$ and $\delta>0$, independent of lattice volume, such that the position kernels satisfy

$$
\|H_g(x-y)\|+\sum_{\mu=1}^4\|R_\mu(x-y)\|
\le C_*e^{-\delta\sum_{\nu=1}^4|x_\nu-y_\nu|}.
$$

Periodizing these kernels gives the finite-torus construction, including the zero modes. Finally,

$$
R_\mu(0)=0,\qquad
\left.\frac{\mathrm d}{\mathrm ds}R_\mu(sk)\right|_{s=0}
=-\frac{\mathrm i}{2}[\gamma\cdot k,\gamma_\mu].
$$

In the regular zero-image formula only its first term contributes to this derivative; its factors other than $R_{\rm cont}(sk)$ equal the identity or one at zero. The second term contains two factors of $q$. Every nonzero-image contribution and $YH_g$ contains $H_g$, whose value and first derivative vanish at zero. Thus the stated continuum transformation follows directly.

## 7. What is now solved

The quadratic action, the original link variation, and the new companion gluino variation satisfy the free Ward identity with exponential locality and a positive gauge Hessian. The fermion operator $D[U]$, its first link derivative, and the original $F$-based link variation have not changed. Therefore the previously established [off-shell three-gluino Ward equation](three_gluino_ward.md) remains a solution of that channel for this same free pair: at $A=0$, the new linear gluino variation vanishes and the new quadratic gauge action does not enter that equation.

This calculation establishes action invariance; it does not calculate the commutator algebra of the new free transformations. The mixed two-gluon/one-gluino cubic Ward equation, a nonlinear gauge-invariant action realizing this Hessian, supercharge-algebra closure, and the supersymmetry quantum master equation remain open. This result supplies the compatible free data required to formulate those equations together.

## 8. Exact replay and limitations of the checks

The [machine-readable verification receipt](blocked_gauge_certificate.json) records the base revision, source hashes, software versions, exact check counts, and the theorem's remaining scope.

Run from the project root:

~~~sh
python3 -I -B n1/blocked_gauge.py
python3 -I -B n1/blocked_gauge_obstructions.py
python3 -I -B n1/mixed_ward_continuum.py
python3 -B verify.py
~~~

The first program checks the unrestricted continuum Clifford polynomials, the gauge-chain repair, the Majorana-compatible free Dirac matrix, positivity on the transverse subspace by exact principal minors, and the complete original-$F$ free Ward matrix on three dense noncommuting algebraic fibers. It separately checks both regular resolvent formulas and evaluates the regular Ward formula directly at the symbolic complex null momentum $(t,0,0,\mathrm i t)$. Omitting the correction $-YH_g$ leaves 48 nonzero Ward entries in the fiber test. The finite fibers are algebraic specializations of the formulas, not an evaluation or truncation of Craig's reconstructed kernel. The proof in §§1–6, rather than these finite tests, establishes convergence and exponential locality of the full image sums.

The obstruction program gives exact counterexamples to three shortcuts: a gauge-compatible hat reconstruction whose pulled-back Maxwell Hessian has a nonzero fourth derivative on the fermion null cone; an invisible pure-gauge mode in the ungauge-fixed bosonic Schur kernel; and two reciprocal gauge-parameter modes individually killed by the scalar block whose nonzero commutator survives. In particular the scalar block $b_0$ is a linear construction aid, not a non-Abelian gauge-algebra homomorphism. These tests do not evaluate Craig's actual reconstruction.

The last new program independently derives the continuum three-gluon contribution by all six signed color permutations and checks the mixed coefficient in eight unrestricted momentum components. All 256 spin/polarization entries vanish only after including the nonlinear gluino variation; omitting it leaves 96 nonzero entries. This fixes a continuum input for the remaining lattice calculation, and does not certify that lattice mixed Ward equation.
