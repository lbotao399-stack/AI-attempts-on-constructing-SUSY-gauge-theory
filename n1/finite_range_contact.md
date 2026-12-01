# A finite-range gauge-invariant contact with an explicit error certificate

This note supplies an actual finite set of coefficients, without a bound
on an unspecified Cartan preimage. The example is a Wilson-transport
completion of the four-gluino contact suggested by the quadratic momentum
jet in [quartic_gluino_matching.md](quartic_gluino_matching.md).

Its full finite-link expression is exactly gauge invariant. The replay
calculates every quartic coefficient and every coefficient of its variation
under a specified finite plaquette gluino charge: all four directions,
four spin components, three colors and four parameter components. This is
the **contact's Ward increment**, which other vertices would have to
cancel, not the complete Ward tensor of the original reconstructed action.

The rules for combining finite kernels and retaining the field-degree-five
and six remainders are in
[finite_range_error_bounds.md](finite_range_error_bounds.md).

## 1. The exactly gauge-invariant finite-link functional

Use the existing conventions

$$
U_{x\mu}^g=g_x^{-1}U_{x\mu}g_{x+\widehat\mu},\qquad
\chi_x^g=g_x^{-1}\chi_xg_x,\qquad
j_\mu^a(x)=\frac12 f^{bac}\chi^b(x)^TC\gamma_\mu\chi^c(x).
$$

Here the current uses the lattice gluino itself, not an implicit inverse
block or the lifted continuum spinor. Define the explicit forward transport

$$
(D_\mu^+j_\nu)(x)
=U_{x\mu}j_\nu(x+\widehat\mu)U_{x\mu}^{-1}-j_\nu(x).
$$

The proposed interaction is

$$
\boxed{\Delta S_{\chi^4}^{\mathrm{finite}}[U,\chi]
=-\frac5{12}\sum_x\sum_{\mu<\nu}
\left\langle D_\mu^+j_\nu-D_\nu^+j_\mu,\,
D_\mu^+j_\nu-D_\nu^+j_\mu\right\rangle_x .}                 \tag{1.1}
$$

The coefficient is the existing $-\tfrac12(\tfrac56)$ from the filter's
quadratic jet. The original adjoint pairing is extended bilinearly to
Grassmann coefficients; (1.1) is not asserted to be a positive norm square.

Each transported current transforms in the frame at $x$:

$$
\begin{aligned}
(U_{x\mu}j_\nu(x+\widehat\mu)U_{x\mu}^{-1})^g
&=g_x^{-1}U_{x\mu}g_{x+\widehat\mu}
g_{x+\widehat\mu}^{-1}j_\nu(x+\widehat\mu)g_{x+\widehat\mu}
g_{x+\widehat\mu}^{-1}U_{x\mu}^{-1}g_x\\
&=g_x^{-1}(U_{x\mu}j_\nu(x+\widehat\mu)U_{x\mu}^{-1})g_x .
\end{aligned}
$$

The invariant pairing proves exact gauge invariance without expanding
the links. Inputs lie at $x,x+\widehat\mu,x+\widehat\nu$, including the
displayed links. This transported expression is the gauge completion;
cutting off a logarithmic coordinate kernel would not prove it.

Additional point-group symmetries can be imposed by averaging the **full
transported functional** over the desired finite group and recertifying
its coefficients. The counts below refer to (1.1) without that extra step.

## 2. A finite Laurent kernel with the required quadratic jet

The field-degree-four term is obtained by setting its transporters to one:

$$
\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4
=-\frac5{12}\sum_{x,\mu<\nu}
\left\langle\Delta_\mu^+j_\nu-\Delta_\nu^+j_\mu,\,
\Delta_\mu^+j_\nu-\Delta_\nu^+j_\mu\right\rangle_x,\qquad
\Delta_\mu^+f(x)=f(x+\widehat\mu)-f(x).                    \tag{2.1}
$$

Equation (2.1) is a Taylor coefficient. The full expression (1.1) retains
the standard nonlinear gauge law.

With $q_\mu(p)=e^{\mathrm ip_\mu}-1$, the current kernel is

$$
-\frac5{12}\left[
\left(\sum_\rho q_\rho(-p)q_\rho(p)\right)\delta_{\mu\nu}
-q_\mu(p)q_\nu(-p)\right].                               \tag{2.2}
$$

Its exact degree-two Taylor coefficient is
$-\tfrac5{12}(p^2\delta_{\mu\nu}-p_\mu p_\nu)$.
It therefore has the same quadratic jet as the local current contact
$-\tfrac12E(1+p^2E)^{-1}$, using the actual filtered kernel's
$E^{(2)}=\tfrac56(p^2\mathbf1-pp^T)$.

Equality of these jets does not provide a bound on the difference of the
full kernels. Formula (2.2) itself is explicit and periodic; its own
coefficient errors can be evaluated without unknown analytic envelopes.

## 3. The finite charge used to measure its Ward increment

Take the gluino component of the finite covariant plaquette transformation

$$
\delta\chi(x)=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
\frac{U_{\mu\nu}(x)-U_{\mu\nu}(x)^{-1}}2\,\xi .
$$

Its linear part in the existing link logarithm is

$$
\delta_0\chi^a(x)=-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
\{\Delta_\mu^+A_\nu^a(x)-\Delta_\nu^+A_\mu^a(x)\}\xi .       \tag{3.1}
$$

This charge component is not asserted to equal the original reconstructed
$R(k)$, or to solve that model's free Ward identity. A different finite
charge requires a new coefficient calculation with that charge.

The fourth-degree variation of (1.1) is exactly the variation of (2.1)
under (3.1). Varying its explicit links contributes first at field degree
five. Those higher contributions are outside this quartic certificate.

The variation including its odd parameter is an even derivation. The
program replaces every gluino slot and moves the parameter to its last
slot by genuine exterior multiplication. It checks the same tensor
independently from

$$
\delta_0\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4
=-\frac56\sum_{x,\mu<\nu}
\left\langle\Delta_\mu^+j_\nu-\Delta_\nu^+j_\mu,\,
\Delta_\mu^+\delta_0j_\nu-\Delta_\nu^+\delta_0j_\mu
\right\rangle_x .                                        \tag{3.2}
$$

## 4. Exact coefficient certificates on every periodic volume

Use the Grassmann coefficient norm of
[finite_range_error_bounds.md](finite_range_error_bounds.md), namely the
sum of ordinary complex moduli in an ordered exterior basis. Its product
constant is one. Let $\|A\|_\infty,\|\chi\|_\infty$ be the maximum over
sites and components, and
$\|\xi\|_1=\sum_{\alpha=1}^4\|\xi_\alpha\|_{\rm coeff}$.
These are estimates on the existing fields, not field renormalizations.

The replay includes every factor in (2.1), retains all Grassmann signs and
combines common translations. Diameter is the maximum pairwise
$\ell^1$ distance between field sites.

| Density | Nonzero monomials | Diameter | Rational coefficient certificate |
|---|---:|---:|---:|
| Quartic contact | 822 | 2 | $1340$ |
| Ward increment, one fixed $\xi_\alpha$ | 15,048 | 3 | $28160$ |
| Ward increment, all four parameter slots | 60,192 | 3 | $112640$ |

The common **existing** color metric factor $\langle T_0,T_0\rangle$
is stripped in this table. In the epsilon basis of the other SU(2)
replays, invariance gives the same diagonal factor for all three
generators. No value for it is imposed here.

The rational certificates sum
$|\operatorname{Re}c|+|\operatorname{Im}c|$, an upper bound on ordinary
complex modulus. The exact ordinary coefficient norms are

$$
700+320\sqrt2
$$

for the contact, and, for each parameter component,

$$
11360+6920\sqrt2+400\sqrt{10}+80\sqrt5
+40(\sqrt{26}+\sqrt{61}+\sqrt{85})
$$

for its Ward increment. Thus the simpler rational certificates give

$$
\begin{aligned}
\frac{\|\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4\|_{\rm coeff}}
 {|\Lambda|}
&\le1340\langle T_0,T_0\rangle\,\|\chi\|_\infty^4,\\
\frac{\|\delta_0\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4\|_{\rm coeff}}
 {|\Lambda|}
&\le28160\langle T_0,T_0\rangle\,
\|A\|_\infty\|\chi\|_\infty^3\|\xi\|_1 .
\end{aligned}                                                   \tag{4.1}
$$

Periodizing the covering-space density proves these bounds on every
finite periodic volume. Coincidences on a small torus can only improve
the triangle bound. There is no division by an action value that can
vanish or be inflated by rescaling a transformation.

## 5. A stronger low-real-momentum certificate

For this section let $\|A\|_{\mathcal F},\|\chi\|_{\mathcal F}$ be the
maximum over components of the Fourier $\ell^1$ sum of the Grassmann
coefficient norm. Fourier inversion uses the existing normalized lattice
sum. These norms dominate the position-space norms and have the
convolution product bound with constant one.

Suppose all external field momenta are real and obey
$|q_\mu(p)|\le\rho$. The exact identity

$$
q_\mu(p+s)=q_\mu(p)+e^{\mathrm ip_\mu}q_\mu(s)
$$

gives $|q_\mu(p+s)|\le2\rho$. This uses ordinary complex modulus and
real momenta, not the real-plus-imaginary coefficient bound.

Each current has four unit-modulus Grassmann monomials. Its variation
at any fixed parameter component has at most 24 unit-weight
forward-derivative terms before cancellations. The program verifies
this for all twelve currents and four parameter components. Therefore

$$
\begin{aligned}
\|j_\mu^a\|_{\mathcal F}
&\le4\|\chi\|_{\mathcal F}^2,\\
\|\delta_0j_\mu^a\|_{\mathcal F}
&\le24\rho\,\|A\|_{\mathcal F}\|\chi\|_{\mathcal F}\|\xi\|_1,\\
\|\Delta_\mu^+j_\nu^a-\Delta_\nu^+j_\mu^a\|_{\mathcal F}
&\le16\rho\,\|\chi\|_{\mathcal F}^2,\\
\|\Delta_\mu^+\delta_0j_\nu^a-\Delta_\nu^+\delta_0j_\mu^a\|_{\mathcal F}
&\le96\rho^2\|A\|_{\mathcal F}\|\chi\|_{\mathcal F}\|\xi\|_1 .
\end{aligned}
$$

There are six direction pairs and three colors, so

$$
\frac5{12}(6\cdot3)16^2=1920,\qquad
\frac56(6\cdot3)16\cdot96=23040.
$$

Combining the two independently valid bounds gives

$$
\begin{aligned}
\frac{\|\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4\|_{\rm coeff}}
 {|\Lambda|}
&\le\langle T_0,T_0\rangle\min\{1340,1920\rho^2\}
\|\chi\|_{\mathcal F}^4,\\
\frac{\|\delta_0\left.\Delta S_{\chi^4}^{\mathrm{finite}}\right|_4\|_{\rm coeff}}
 {|\Lambda|}
&\le\langle T_0,T_0\rangle\min\{28160,23040\rho^3\}
\|A\|_{\mathcal F}\|\chi\|_{\mathcal F}^3\|\xi\|_1 .
\end{aligned}                                                   \tag{5.1}
$$

This controls a concrete nonzero SUSY increment; it does not infer a
uniform error from agreement at finitely many sampled momenta.

## 6. Exact four-gluino polarization, retaining all external factors

Use the existing matching calculation's four null momenta and spinors:

$$
\begin{gathered}
p_1=\tau(1,\mathrm i,0,0),\quad p_2=\tau(1,-\mathrm i,0,0),
\quad p_3=-p_1,\quad p_4=-p_2,\\
(u_1,u_2,u_3,u_4)=(e_1,e_4,e_3,e_2),\qquad
(T_0,T_1,T_0,T_1),\qquad \chi_i=\Pi(p_i)u_i\eta_i .
\end{gathered}
$$

The program evaluates all 822 monomials on these external fields. Before
the factor $-5/12$ and the external $\Pi$'s, the complete Laurent
coefficient of $\eta_1\eta_2\eta_3\eta_4$ is

$$
-8+4e^{2\mathrm i\tau}+4e^{-2\mathrm i\tau}=-16\sin^2\tau .
$$

Each original external factor is

$$
\Pi(p_i)=\frac{4\sin(\tau/2)\sinh(\tau/2)}{\tau^2},
\qquad \Pi(p_i)|_{\tau=0}=1.
$$

The full coefficient for **this finite contact** is consequently

$$
\frac{20}{3}\sin^2\tau
\left(\frac{4\sin(\tau/2)\sinh(\tau/2)}{\tau^2}\right)^4
\langle[T_0,T_1],[T_0,T_1]\rangle ,
$$

with exact second derivative

$$
\frac{40}{3}\langle[T_0,T_1],[T_0,T_1]\rangle .
$$

This agrees with the main construction's certified quadratic jet. It is
not equality of the complete momentum kernels. Omitting the $\Pi$
factors changes the finite contact's degree-six Taylor coefficient by
$-1/54$, after stripping the same color factor; the code checks it.
These null momenta are complex analytic polarizations. The real-momentum
bound in §5 is a separate assertion.

## 7. Reproduction and coefficient export

Run

```bash
python -I -B n1/finite_range_contact.py
```

The replay checks noncommuting SU(2) transport covariance with symbolic
currents and exact rational group matrices. Omitting the transports
fails that test. It constructs the full finite tensors, verifies the
independent even-product variation, evaluates all coefficient norms,
checks the low-momentum counting constants, and evaluates the complete
four-gluino polarization.

To obtain every coefficient as finite data, run

```bash
python -I -B n1/finite_range_contact.py --json-prefix /tmp/susy_contact
```

The two JSON files contain the contact density and its Ward increment,
including the common rational factor, component labels, site offsets and
stripped existing metric factor. All coefficients are Gaussian integers
before multiplication by $-5/12$.

A complete finite-range candidate must combine this increment with its
other quartic variations and the insertions $\delta_1S_3,\delta_2S_2$,
using its actual finite transformations. Summing tensors before their
norms captures cancellations; summing separate bounds remains valid.
Lower Ward orders and field-order remainders must also be included as
in [finite_range_error_bounds.md](finite_range_error_bounds.md).

The result is an exactly gauge-invariant, explicitly evaluable interaction
and an error budget for its SUSY increment. It makes no claim about
normalized quantum Ward expectations or unknown higher-momentum
coefficients of a Cartan-selected completion.
