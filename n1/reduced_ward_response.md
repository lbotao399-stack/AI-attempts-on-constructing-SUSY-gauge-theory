# Exact normalized quantum error for a SUSY-breaking coupling mismatch

This note controls an actual quantum error over the **entire integration
domain** of the existing reduced SU(2) model. It uses the physical
normalization, real gauge coordinates and Berezin orientation of
[zero_mode_quantum.md](zero_mode_quantum.md). Constant modes are retained
before quantization; nonconstant four-dimensional virtual modes are absent.
The action here is the fine reduced SYM matrix action. The nonlinear
coarse action from stationary Gaussian elimination and its one-Picard
approximation are separate constructions.

The perturbation changes the bosonic coefficient while keeping the
Majorana coefficient and the SUSY transformations fixed. It therefore
breaks supersymmetry. The resulting partition function, one explicit
normalized SUSY Ward insertion and an error bound for every bounded
bosonic observable can all be computed exactly. No small-field
restriction or uniform inverse of the massless Dirac matrix is used.

## 1. The perturbed action and its exact normalization

Retain the existing parameter $s=|\Lambda|/g^2>0$, color Gram matrix
$Q=A^T A$, Majorana pairing $C$ and
$d(A)=\gamma^\mu\operatorname{ad}(A_\mu)$. The twelve real gauge
coordinates and twelve independent fermions have the same normalization
as the reduced integral. Let $\varepsilon>-1$ be a relative error in
the coefficient of the bosonic term alone:

$$
S_\varepsilon(A,\psi)
=\frac{s(1+\varepsilon)}2
   \sum_{\mu<\nu}\|[A_\mu,A_\nu]\|^2
 +\frac s2\psi^TCd(A)\psi .                         \tag{1.1}
$$

The fields and the original transformations have not been rescaled.
The fermion integral is the same polynomial for every $\varepsilon$:

$$
\frac1{\operatorname{Pf}C}\int d\psi\,
 e^{-s\psi^TCd(A)\psi/2}
=4s^6\det Q.
$$

In the existing Lebesgue measure on the gauge coordinates, the previously
evaluated integral is

$$
Z(s,0)=32\sqrt2\,\pi^{13/2}s^{3/2}.
$$

Changing both action coefficients to $s(1+\varepsilon)$ would multiply
the fermion polynomial by $(1+\varepsilon)^6$. Removing exactly that
factor gives the normalization for (1.1):

$$
\begin{aligned}
Z(s,\varepsilon)
&=(1+\varepsilon)^{-6}Z(s(1+\varepsilon),0)\\
&=32\sqrt2\,\pi^{13/2}s^{3/2}(1+\varepsilon)^{-9/2},\\
\boxed{\frac{Z(s,\varepsilon)}{Z(s,0)}
&=(1+\varepsilon)^{-9/2}.}
\end{aligned}                                      \tag{1.2}
$$

The measure is positive after the fixed Berezin orientation and is finite
for every $\varepsilon>-1$. These statements use the actual reduced
Pfaffian, rather than replacing fermions by ordinary random variables.

Differentiating (1.2) in the bosonic error gives

$$
\left\langle\frac12\sum_{\mu<\nu}
 \|[A_\mu,A_\nu]\|^2\right\rangle_\varepsilon
=-\frac1s\,\partial_\varepsilon\log Z(s,\varepsilon)
=\frac9{2s(1+\varepsilon)}.                         \tag{1.3}
$$

At each fixed gauge field the finite Berezin polynomial instead gives

$$
\begin{aligned}
\frac1{\operatorname{Pf}C}\int d\psi\,
 \left(\frac12\psi^TCd(A)\psi\right)
 e^{-s\psi^TCd(A)\psi/2}
&=-\partial_s(4s^6\det Q)\\
&=-24s^5\det Q.
\end{aligned}
$$

Multiplication by the unchanged bosonic weight and integration therefore
give, independently of $\varepsilon$,

$$
\left\langle\frac12\psi^TCd(A)\psi\right\rangle_\varepsilon
=-\frac6s.                                         \tag{1.4}
$$

This is a polynomial identity even at $\det Q=0$. No singular
pointwise inverse of $d(A)$ occurs.

## 2. A complete SUSY Ward calculation

At constant fields $F_{\mu\nu}=[A_\mu,A_\nu]$. Retain

$$
\delta A_\mu^a=-\psi^{aT}C\gamma_\mu\xi,\qquad
\delta\psi^a=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
                          F_{\mu\nu}^a\xi .
$$

Use the following explicitly specified odd spinor observable:

$$
O_\alpha
=\sum_{\mu<\nu,a}
 F_{\mu\nu}^a(\gamma_\mu\gamma_\nu\psi^a)_\alpha .
$$

For each $\alpha$, turn on only the corresponding parameter component,
and extract its coefficient with that odd parameter ordered last.
The notation $[\xi_\alpha]$ below means this extraction. Combine the
four coefficients before performing the bosonic integral.

The variation of the fermion slot gives

$$
\begin{aligned}
&-\sum_{\substack{\mu<\nu,\ \rho<\sigma\\a}}
 \operatorname{tr}
   (\gamma_\mu\gamma_\nu\gamma_\rho\gamma_\sigma)
 F_{\mu\nu}^aF_{\rho\sigma}^a\\
&\hspace{25mm}=4\sum_{\mu<\nu,a}(F_{\mu\nu}^a)^2 .
\end{aligned}                                      \tag{2.1}
$$

For the gauge slots, moving the parameter to the right retains the
fermion signs. The two differentiated commutator terms give

$$
\begin{aligned}
\sum_{\substack{\mu<\nu\\a,b,c}}\big[
 &-\epsilon^{abc}A_\nu^c\,\psi^{aT}C\gamma_\nu\psi^b\\
 &+\epsilon^{abc}A_\mu^b\,\psi^{aT}C\gamma_\mu\psi^c
\big]
&=3\psi^TCd(A)\psi .
\end{aligned}                                      \tag{2.2}
$$

Each direction occurs in three of the six direction pairs. Equations
(2.1) and (2.2) give the exact polynomial identity

$$
\boxed{\sum_{\alpha=1}^4[\xi_\alpha]\,
 \delta_{\xi_\alpha}O_\alpha
=4\sum_{\mu<\nu}\|[A_\mu,A_\nu]\|^2
 +3\psi^TCd(A)\psi.}                               \tag{2.3}
$$

The replay verifies it with all twelve commuting gauge indeterminates,
all twelve independent fermion generators, and all four parameter
components. It also verifies the underlying reduced action symmetry
and the three-fermion Fierz cancellation.

Using (1.3) and (1.4), the normalized quantum result is

$$
\begin{aligned}
\left\langle
 \sum_{\alpha=1}^4[\xi_\alpha]\delta_{\xi_\alpha}O_\alpha
\right\rangle_\varepsilon
&=\frac{36}{s(1+\varepsilon)}-\frac{36}{s}\\
&=\boxed{-\frac{36\varepsilon}{s(1+\varepsilon)}} .
\end{aligned}                                      \tag{2.4}
$$

The entire combined insertion is integrable after Berezin integration.
This is an actual Ward response to a breaking perturbation, not merely
an estimate of a classical coefficient.
At fixed nonzero $\varepsilon$, its explicit $1/s$ factor prevents a
uniform bound as $s\downarrow0$. The uniformity in $s$ established in
§3 concerns the normalized bosonic likelihood bound.

The action-defect insertion can also be evaluated without a bosonic
integration-by-parts argument. The gauge-slot variation of the
fermion action vanishes by the three-fermion Fierz identity; hence its
fermion-slot variation is minus the variation of the original bosonic
potential. Finite Berezin integration by parts has zero divergence
because $\delta\psi$ is independent of $\psi$. At fixed $A$ it gives

$$
\begin{aligned}
&\sum_\alpha[\xi_\alpha]\int d\psi\,
 O_\alpha\,\delta_{\xi_\alpha}
   \left(\frac12\sum_{\mu<\nu}\|F_{\mu\nu}\|^2\right)
 e^{-s\psi^TCd(A)\psi/2}\\
&\qquad=-\frac4s
  \sum_{\mu<\nu}\|F_{\mu\nu}\|^2
  \int d\psi\,e^{-s\psi^TCd(A)\psi/2}.
\end{aligned}                                      \tag{2.5}
$$

Multiplication by the factor $s\varepsilon$ in
$\delta S_\varepsilon$ gives

$$
\left\langle
 \sum_\alpha[\xi_\alpha]O_\alpha
       \delta_{\xi_\alpha}S_\varepsilon
\right\rangle_\varepsilon
=-\frac{36\varepsilon}{s(1+\varepsilon)},
$$

the same value as (2.4). This derivation controls the insertion despite
the known flat directions and divergent quadratic gauge-field moment.

For a one-percent error the answers are exact:

$$
\varepsilon=\frac1{100}:
 \quad-\frac{36}{101s},\qquad
\varepsilon=-\frac1{100}:
 \quad\frac4{11s}.
$$

The formula also converts a desired Ward tolerance into an explicit
restriction on the breaking coefficient. For every $s\ge1$,
$$
|\varepsilon|\le\frac1{36000001}
\quad\Longrightarrow\quad
\left|\left\langle
 \sum_{\alpha=1}^4[\xi_\alpha]\delta_{\xi_\alpha}O_\alpha
\right\rangle_\varepsilon\right|
\le\frac{36|\varepsilon|}{s(1-|\varepsilon|)}
\le\frac{36}{36000000s}
=\frac1{10^6s}\le\frac1{10^6}.
$$
This restricts this particular physical Ward insertion; it is not a
bound for every possible breaking interaction.

Changing both coefficients in (1.1) together gives zero instead; it is
a supersymmetric change of the common coupling. That is not the
perturbation tested here.

## 3. A global bound for every bounded bosonic observable

Let the normalized bosonic measures after Berezin integration be
$\mu_{s,\varepsilon}$ and $\mu_{s,0}$. Their Radon--Nikodym ratio is
explicit:

$$
\frac{d\mu_{s,\varepsilon}}{d\mu_{s,0}}(A)
=(1+\varepsilon)^{9/2}
 \exp\left[-\frac{s\varepsilon}{2}
             \sum_{\mu<\nu}\|[A_\mu,A_\nu]\|^2\right].
$$

Equation (1.2) computes its second moment for
$\varepsilon>-1/2$. Expanding the square and using that the ratio has
mean one gives

$$
\int\left|
 \frac{d\mu_{s,\varepsilon}}{d\mu_{s,0}}-1
\right|^2d\mu_{s,0}
=\frac{(1+\varepsilon)^9}{(1+2\varepsilon)^{9/2}}-1
=\left(1+\frac{\varepsilon^2}{1+2\varepsilon}\right)^{9/2}-1.
                                                               \tag{3.1}
$$

For any bounded complex bosonic observable $O$, Cauchy--Schwarz yields

$$
\boxed{
|\langle O\rangle_\varepsilon-\langle O\rangle_0|
\le\|O\|_\infty
\left[
 \left(1+\frac{\varepsilon^2}{1+2\varepsilon}\right)^{9/2}-1
\right]^{1/2}.}                                    \tag{3.2}
$$

The same bound holds with the $L^2(\mu_{s,0})$ norm for any observable
in that space. It is uniform in every $s>0$ and includes all real
gauge fields of the reduced model.

If $|\varepsilon|\le1/100$, then

$$
\frac{\varepsilon^2}{1+2\varepsilon}\le\frac1{9800},
\qquad
\left(\frac{9801}{9800}\right)^9
 <\left(\frac{2117}{2116}\right)^2 .
$$

The last inequality is checked by exact integer cross-multiplication.
Since $2116=46^2$, it proves

$$
\boxed{
|\langle O\rangle_\varepsilon-\langle O\rangle_0|
<\frac{\|O\|_\infty}{46}
}\quad
(\|O\|_\infty>0,\ |\varepsilon|\le1/100).             \tag{3.3}
$$

The zero observable has zero error. This estimate does not bound
arbitrary unbounded functions of $A$: the original model already has
an infinite quadratic gauge-field moment. The action insertion in
(2.3) is controlled by its explicit integration, not by falsely
assuming that moment is finite.

## 4. What can be inherited from pure Yang--Mills

The change in this reduced model is exactly calculable because its
finite normalization and insertion integrals were already constructed.
In four dimensions a comparable transfer requires cutoff-uniform
control of the new normalized weight and inserted observables; the
pure-gauge continuum theorem does not provide that for an adjoint
gluino automatically. [Primary-source dependency audit](ym_inheritance.md)

There is an exact perturbative distinction in the repository's
already-stated background-Feynman heat calculation. In its existing
adjoint trace and coupling convention,

$$
\begin{aligned}
\text{gauge and ghost:}\quad&
\frac12\left(-\frac53\right)-\frac1{12}
=-\frac{11}{12},\\
\text{adjoint Majorana addition:}\quad&
-\frac14\left(-\frac23\right)=\frac16,\\
\text{combined:}\quad&
-\frac{11}{12}+\frac16=-\frac34 .
\end{aligned}
$$

The resulting logarithmic coupling counterterm coefficients are

$$
4(-2)\left(-\frac{11}{12}\right)=\frac{22}{3},
\qquad
4(-2)\left(-\frac34\right)=6.
$$

The difference is $-4/3$. The replay reuses the exact Clifford and
adjoint traces in [joint_one_loop.py](joint_one_loop.py). This shows
that the gluino changes a marginal ultraviolet counterterm. It is
not a nonperturbative universality theorem and is not a further claim
attributed to the October pure-YM construction.

## 5. Verification and scope

Run

~~~sh
python3 -I -B n1/reduced_ward_response.py
~~~

The algebra replay is exact in all bosonic and fermionic coordinates
of this reduced model. It retains each parameter component separately
before forming the traced observable. The normalization and moments
come from the existing full reduced integral; no Monte Carlo estimate
or fitted tail is used.

This provides a normalized quantum SUSY-error calculation and global
observable stability for one stated breaking direction. It complements
the integration-domain certificate in
[reduced_quantum_error.md](reduced_quantum_error.md). It does not bound
all symmetry-breaking interactions, all antifield-dependent master
coefficients, nonconstant loop contributions, or the four-dimensional
continuum limit. Uniformity in $s$ within a twelve-mode model does not
increase the number of dynamical modes to a four-dimensional field
theory.
