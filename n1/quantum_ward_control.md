# What a controlled lattice SUSY error must bound

This note separates a classical error certificate from a quantum Ward
estimate. It uses the compact-link action and its fixed Majorana pairing
when discussing the existing regulator. It introduces no change to that
action or its normalization. The finite-dimensional examples in Section 5
are independent diagnostic models.

**Result.** A small action-variation coefficient controls a normalized
quantum Ward identity if the corresponding normalized insertions are
uniformly integrable, the measure variation is included, and integration
domain boundary terms are controlled. The existing finite-volume
normalization theorem supplies none of these estimates uniformly in the
lattice spacing and volume. An exact Gaussian example below has a
partition function bounded above and below, a breaking coefficient
`m^3 -> 0`, and a Ward expectation tending to `-1`.

## 1. The finite-dimensional identity, including the measure

Fix a finite periodic lattice. Let `S` be its full action, `chi` its finitely
many Grassmann components, and `d mu_H` the product Haar measure on its
links. Use the fixed Berezin orientation from
[the finite-volume normalization proof](constant_quartic.md). Define

$$
Z=\int_{\mathcal A}d\mu_H\,d\chi\ e^{-S},\qquad
\langle O\rangle=Z^{-1}\int_{\mathcal A}d\mu_H\,d\chi\ Oe^{-S},
\qquad Z\ne0.
$$

Here `mathcal A` is the integration domain, including the admissibility
restriction if it is used. The variation `delta` includes one fixed odd
supersymmetry parameter and is therefore even, as in the repository's
classical Ward equations. In particular its product rule has no additional
sign. All equations below are coefficientwise in that parameter.

Choose left-invariant vector fields `E_I` on the link groups and write the
link part of the variation as `sum_I X_I E_I`; `I` labels link and adjoint
direction. Write `Y_alpha=delta chi_alpha` for its fermion part. The
infinitesimal Haar--Berezin Jacobian is

$$
\mathcal J_\delta
=\sum_I E_I X_I
 -\sum_\alpha\frac{\partial^L Y_\alpha}{\partial\chi_\alpha}.
\tag{1.1}
$$

The Haar divergence of each `E_I` is zero. In local real coordinates with
Haar density `rho_H`, the first term is equivalently
`rho_H^{-1} sum_i partial_i(rho_H delta x_i)`. The second term is the
fermionic part of the supertrace; its minus sign is essential. An additional
field-dependent measure density would contribute its logarithmic variation
to (1.1).

The sign can also be derived directly. For an even function `F`, and then
coefficientwise for general insertions,

$$
\begin{aligned}
\int_{\mathcal A}d\mu_H\,d\chi\ \sum_I X_I E_I F
 &=\int_{\partial\mathcal A}d\sigma_H\,d\chi\ F(X\cdot n)
   -\int_{\mathcal A}d\mu_H\,d\chi\ F\sum_I E_I X_I,\\
0=\int d\chi\ \frac{\partial^L}{\partial\chi_\alpha}(Y_\alpha F)
 &=\int d\chi\left[
   \frac{\partial^L Y_\alpha}{\partial\chi_\alpha}F
   -Y_\alpha\frac{\partial^L F}{\partial\chi_\alpha}\right].
\end{aligned}
$$

The same combined formula holds for odd `F`: the displayed multiplication
order keeps the odd coefficient `Y_alpha` on the left. Put `F=O e^{-S}`
and denote the outward boundary flux by

$$
\mathcal B(O)
=\int_{\partial\mathcal A}d\sigma_H\,d\chi\
 Oe^{-S}(X\cdot n).
$$

The exact normalized Ward identity is

$$
\boxed{\langle\delta O\rangle
=\langle O(\delta S-\mathcal J_\delta)\rangle
 +\frac{\mathcal B(O)}{Z}.}
\tag{1.2}
$$

Taking `O=1` gives
`<delta S-J_delta>=-B(1)/Z`. Thus the equivalent connected identity is

$$
\langle\delta O\rangle
=\langle O(\delta S-\mathcal J_\delta)\rangle_c
 +\frac{\mathcal B(O)-\langle O\rangle\mathcal B(1)}{Z},
\tag{1.3}
$$

where `<AB>_c=<AB>-<A><B>`. No positivity assumption was used in deriving
these identities.

A sharp admissibility boundary must not silently be discarded. The site's
gauge variation is tangent to the admissible domain, but a supersymmetry
variation need not be. To avoid any smoothness assumption at intersections
of boundary faces, use a smooth cutoff `h(U)` supported inside the domain.
Then define `Z_h` and the expectation with the weight `h e^{-S}`. Equation
(1.2) holds with

$$
\mathcal B_h(O)=-\int d\mu_H\,d\chi\ O(\delta h)e^{-S}.
\tag{1.4}
$$

A sharp-domain version follows if these integrals converge along an
exhaustion. Boundary suppression, tangency, or a bound for (1.4) is a
separate mathematical input. A variation specified only by Taylor
coefficients at the vacuum also needs a definition on the actual
integration domain before (1.2) can be applied there.

## 2. A sufficient uniform quantum error criterion

For any Grassmann polynomial insertion `F`, define the nonnegative
finite-volume quantity

$$
\mathcal N(F)
=\int_{\mathcal A}d\mu_H\left|
    \int d\chi\ F e^{-S}\right|.
\tag{2.1}
$$

For an insertion containing the external odd parameter, take the absolute
value of its specified coefficient. Fermionic integration has already
been performed inside the absolute value. A pointwise norm on a Grassmann
polynomial must not be treated as a probability norm on fermion fields.

Equation (1.2) implies the exact bound

$$
|\langle\delta O\rangle|
\le\frac{\mathcal N\bigl(O(\delta S-\mathcal J_\delta)\bigr)}{|Z|}
 +\frac{|\mathcal B(O)|}{|Z|}.
\tag{2.2}
$$

Restore the lattice spacing `a`, and let `L` denote the finite lattice
periods. Suppose the **full measure defect**, including all field orders,
can be written

$$
\delta S_{a,L}-\mathcal J_{\delta,a,L}
=\varepsilon_{a,L}\,r_{a,L}.
$$

For a specified family of renormalized observables `O_{a,L}`, sufficient
bounds are

$$
\frac{\mathcal N_{a,L}(O_{a,L}r_{a,L})}{|Z_{a,L}|}\le C_O,
\qquad
\frac{|\mathcal B_{a,L}(O_{a,L})|}{|Z_{a,L}|}\le\beta_O(a,L),
\tag{2.3}
$$

with `C_O` independent of the limits being taken. They yield

$$
|\langle\delta O_{a,L}\rangle|
\le C_O|\varepsilon_{a,L}|+\beta_O(a,L).
\tag{2.4}
$$

More generally `C_O` may depend on `a,L`, but the required condition is
`C_O(a,L)|epsilon_{a,L}| -> 0`, together with the boundary bound tending
to zero. This product is the relevant error certificate. A lower bound
for the partition function by itself is not sufficient, as Section 5
shows. Conversely the unnormalized partition function need not have a
volume-independent positive lower bound if the relative bounds (2.3)
hold. Ratios (2.3) are unchanged by multiplying the integration measure by
a field-independent constant.

An extensive defect needs an extensive estimate. For example, if its
renormalized form is `epsilon a^4 sum_x r(x)`, (1.3) requires control of

$$
a^4\sum_x\bigl|\langle O_{a,L}r(x)\rangle_c\bigr|,
\tag{2.5}
$$

not just a bound on each bare coefficient. Physical-volume dependence,
short-distance contact terms and field-renormalization factors belong in
this estimate. Smearing and separated insertions can be used to specify
which correlation functions are being controlled.

If the renormalized correlation functions have a continuum limit, if the
lattice variation converges on those insertions to the desired continuum
variation with expectation error bounded by `tau_O(a,L)`, and if the
right-hand side of

$$
|\langle\delta_{\rm cont}O_{a,L}\rangle|
\le\tau_O(a,L)+C_O(a,L)|\varepsilon_{a,L}|+\beta_O(a,L)
\tag{2.6}
$$

tends to zero, then that limit satisfies the corresponding quantum Ward
identity. This is a sufficient implication for an existing limit. It
does not prove existence of the continuum correlation functions or
uniformity of a subsequent infinite-volume limit.

## 3. What the existing massless finite-volume result supplies

For the original bilinear-gluino compact-link action, let `K=CD[U]` be its
antisymmetric fermion matrix. The fixed Majorana phase gives a
nonnegative Pfaffian weight and the existing result is

$$
0<Z/\operatorname{Pf}C<\infty
$$

at every fixed finite volume and zero topological angle. Insertions are
Pfaffian minors, hence bounded-coefficient polynomial insertions have
finite unnormalized integrals there. This is enough to define the
normalized finite-volume expectations. It gives no uniform bound for
(2.3) or (2.5).

An explicit sufficient estimate shows the missing spectral input. If
`K[U]` is invertible and `||K[U]^{-1}|| <= 1/m` uniformly, then a monomial
with `2r` distinct fermion components obeys

$$
\left|\int d\chi\ \chi_{i_1}\cdots\chi_{i_{2r}}
           e^{-\chi^TK\chi/2}\right|
\le |\operatorname{Pf}K|\,(2r-1)!!\,m^{-r}.
\tag{3.1}
$$

Indeed its Pfaffian-minor formula is `Pf K` times a Pfaffian of the
restricted inverse, up to a sign. That Pfaffian contains `(2r-1)!!`
pairings, each a product of `r` inverse-matrix entries. For a sum of
monomials with coefficient absolute sum `M_O`, positivity then bounds
its normalized integral by `M_O(2r-1)!!m^{-r}`. One may replace the
pointwise gap by appropriate integrable inverse-matrix moment bounds,
but those are new estimates.

The massless operator has a kernel at the identity-link background, so
such a uniform gap does not hold on the existing admissible domain.
Zeros need not make a fixed Pfaffian-minor integral divergent: the minors
are polynomials even where an inverse formula is singular. They do
prevent using (3.1) with a volume-independent positive `m` without
further information about the weighted distribution of small eigenvalues.

The Ginsparg--Wilson and gamma-five Hermiticity identities bound `D`
from above, not its inverse. They give

$$
D+D^\dagger=D^\dagger D=DD^\dagger,
\qquad |\lambda-1|=1,
\qquad \|D\|\le2.
$$

Here the eigenvalue identity follows from
`2 Re lambda=|lambda|^2`; the normalization is the existing unit-width
Ginsparg--Wilson relation. It allows `lambda=0`. The explicit noncommuting
background in the normalization proof establishes an open set with
nonzero Pfaffian; it does not bound the relative contributions of its
complement as the lattice and physical volume change.

Adding a four-gluino interaction also changes this discussion: the
fermion integral is no longer the Pfaffian of the same bilinear matrix.
The original positivity result must not be transferred to that modified
action without a separate proof.

## 4. A finite-range classical certificate is only one input

A spatial tail bound controls a quantum Ward error once it bounds the
full defect in (2.2) and the insertion constant is controlled. For
example, if a truncation radius `R` gives

$$
|\varepsilon_R|\le K(1+R)^s e^{-\rho R},
\qquad \rho>0,
$$

and an available normalized insertion estimate is `C_O(a,L)`, then a
certified radius for tolerance `eta` must satisfy

$$
C_O(a,L)K(1+R)^s e^{-\rho R}\le\eta.
\tag{4.1}
$$

The radius can be chosen by an integer search using a certified tail
envelope. If `C_O(a,L)` is unknown, the same tail bound certifies a
classical kernel error, not the quantum tolerance `eta`.

A second issue is that a small coefficient in a smooth-field expansion
is not a bound on all ultraviolet configurations. For the ordinary
forward difference, direct expansion gives

$$
\frac{f_{n+1}g_{n+1}-f_ng_n}{a}
-\frac{f_{n+1}-f_n}{a}g_n
-f_n\frac{g_{n+1}-g_n}{a}
=\frac{(f_{n+1}-f_n)(g_{n+1}-g_n)}{a}.
$$

For `f_n=g_n=(-1)^n` the right side is exactly `4/a`. Writing it as
`a (forward difference f)(forward difference g)` does not make it
uniformly small on fields sampled by a quantum integral.

## 5. Exact amplification and missing-term controls

All examples use two integrated Grassmann variables with
`integral(barpsi psi)=-1`. Thus
`integral exp(-m barpsi psi)=m>0`. The odd parameter `xi` is not
integrated and is written on the right. These conventions specify the
examples; they do not rescale any lattice field.

### 5.1 A small defect and a vanishing normalization

Take

$$
S=m\bar\psi\psi,\qquad
\delta\bar\psi=\xi,\quad\delta\psi=0,\qquad O=\bar\psi.
$$

Then

$$
\mathcal J_\delta=0,\quad
\delta S=-m\psi\xi,\quad
Z=m,\quad
\int d\bar\psi\,d\psi\ O\delta S\,e^{-S}=m\xi,
\quad\langle\delta O\rangle=\xi.
$$

The coefficient `m` tends to zero, but the normalized Ward error does not.
The last integral uses the orientation just specified; its ordered
integration symbols do not introduce a second orientation convention.

### 5.2 Uniformly positive normalization is still insufficient

For `m>0` and `epsilon>=0`, integrate a real variable `x` and take

$$
S=\frac12(m^2+\varepsilon)x^2+m\bar\psi\psi,
\qquad
\delta x=\psi\xi,\quad
\delta\bar\psi=mx\xi,\quad\delta\psi=0.
$$

The Jacobian is zero and Gaussian decay removes the boundary term.
Expanding the two action variations, with `xi psi=-psi xi`, gives

$$
\begin{aligned}
\delta S
 &=(m^2+\varepsilon)x\psi\xi
   +m(mx\xi)\psi\\
 &=(m^2+\varepsilon)x\psi\xi-m^2x\psi\xi
 =\varepsilon x\psi\xi.
\end{aligned}
$$

For `epsilon=0` this is an exact action symmetry. Choose
`O=barpsi x`. Direct Berezin and Gaussian integration gives

$$
\begin{gathered}
Z=m\sqrt{\frac{2\pi}{m^2+\varepsilon}},\qquad
\langle x^2\rangle=\frac1{m^2+\varepsilon},\qquad
\langle\bar\psi\psi\rangle=-\frac1m,\\
\delta O=(mx^2+\bar\psi\psi)\xi,\\
\boxed{\langle\delta O\rangle
=\left(\frac{m}{m^2+\varepsilon}-\frac1m\right)\xi
=-\frac{\varepsilon}{m(m^2+\varepsilon)}\xi
=\langle O\delta S\rangle.}
\end{gathered}
$$

Set `epsilon=m^3` and `0<m<=1`. Every quantity is explicit:

$$
\delta S=m^3x\psi\xi,\qquad
\pi\le Z^2=\frac{2\pi}{1+m}\le2\pi,
\qquad
\langle\delta O\rangle=-\frac{\xi}{1+m}
\longrightarrow-\xi.
\tag{5.1}
$$

Thus even a uniform positive lower bound for `Z`, and a bare breaking
coefficient tending to zero, do not replace uniform control of
the inserted correlation. This is an infrared amplification example,
not a claim that the same amplification has been proved in SYM.

### 5.3 Exact action invariance without measure invariance

Let `x` lie on a circle with normalized Haar measure `dx/(2 pi)`. Take

$$
S=m\bar\psi\psi,\quad
\delta x=\sin x\,\psi\xi,\quad
\delta\bar\psi=\delta\psi=0,\quad O=\bar\psi\cos x.
$$

Then `delta S=0` and there is no boundary, but

$$
\mathcal J_\delta=\cos x\,\psi\xi,\qquad
\langle\delta O\rangle
=-\langle\bar\psi\psi\sin^2x\rangle\xi
=\frac{\xi}{2m}
=-\langle O\mathcal J_\delta\rangle.
$$

This is a compact, exact diagnostic for the missing Jacobian term.

### 5.4 Zero bulk defect with nonzero boundary flux

On `0<=x<=1`, take the same fermion action and

$$
\delta x=\psi\xi,\qquad
\delta\bar\psi=\delta\psi=0,\qquad O=\bar\psi x.
$$

Now `delta S=J_delta=0`, while

$$
\langle\delta O\rangle=-\frac\xi m,
\qquad
\frac{\mathcal B(O)}Z
=\frac1m\left[
\int d\chi\ \bar\psi x\psi\xi e^{-m\bar\psi\psi}
\right]_{x=0}^{x=1}
=-\frac\xi m.
$$

Dropping the domain contribution would give the wrong identity.

## 6. What chiral restoration establishes, and what remains to prove

Suzuki's renormalized Ward analysis of four-dimensional pure `N=1` SYM
permits mass subtraction, supercurrent mixing and a possible
three-fermion breaking. In the paper's notation the generalized BRS
consistency condition proves, to all orders of perturbation theory,

$$
Z_\chi=\tfrac12 Z_P,\qquad Z_{3F}=0,\qquad
M-\frac{Z_\chi}{a}\longrightarrow0
\quad\hbox{at the supersymmetric mass tuning}.
$$

Here `M` is the bare gluino mass; `Z_chi,Z_P` are the SUSY and chiral
mass-subtraction coefficients, and `Z_3F` is the three-fermion mixing
coefficient. The discrete chiral remnant can forbid the mass term.
These perturbative statements are not nonperturbative bounds for (2.3)
or a construction of the continuum measure.
[Suzuki, Sections 4 and 6, Eqs. (4.20)--(4.23), (6.17), (6.19)](https://arxiv.org/pdf/1202.2598)

For the original massless Ginsparg--Wilson construction, the exact chiral
structure is an available ingredient. A numerical or finite-range
approximation must either retain that structure, bound its breaking in
the renormalized Ward identities, or tune the resulting relevant mass
term. Setting a bare mass coefficient to zero is not itself the latter
bound. Renormalized current normalization, mixing and contact terms
also have to be specified for the observables in (2.3).

The next quantum bottleneck is therefore concrete: establish normalized
insertion bounds such as (2.3) or (2.5), including the Jacobian and
admissibility term, along a specified continuum trajectory. Classical
stationarity or Taylor-kernel residual certificates can supply the
factor `epsilon`; they do not supply the multiplier `C_O`.

For context, the Leibniz no-go theorem assumes a nontrivial
translation-invariant product and an ordinary Leibniz difference
operator with holomorphic momentum symbols on annuli. Its locality
assumption includes exponential decay, not just finite range. It is not
a no-go theorem for every field-dependent deformed lattice charge or
stationary BV construction.
[Kato--Sakamoto--So, Section 2, Eqs. (2.2)--(2.7)](https://arxiv.org/pdf/0810.2360)

## 7. Exact replay

Run

~~~sh
python3 -I -B n1/quantum_ward_control.py
~~~

The program implements the three-generator exterior algebra and the
left fermion derivatives directly. It verifies (1.1)'s sign, all four
normalized counterexamples, the exact Gaussian limit (5.1), and the
ultraviolet forward-difference control. Reversing the fermionic
divergence sign fails its `O=1` identity. These tests establish the
displayed finite-dimensional algebra; they do not certify a quantum
continuum limit of the lattice gauge theory.
