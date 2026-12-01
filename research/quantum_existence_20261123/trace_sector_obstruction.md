# Why two natural trace-sector repairs still have zero normalization

This note concerns only the periodic deformed twisted `U(N)` regulator in
[the scalar-charge regulator](../../n4/exact_q_regulator.md). It uses the already-established zero radial
marginal theorem in [the partition-function proof](../../n4/partition_function.md). It does not establish a
no-go theorem for all supersymmetric lattice theories.

## 1. Removing only the global site-fermion doublet

Use the unit vector in the space of site matrices whose value at every
site is the identity matrix divided by `sqrt(N V)`. The coefficients of
the site fields in this direction are

$$
\eta_0=\frac{1}{\sqrt{NV}}\sum_n\operatorname{Tr}\eta(n),\qquad
d_0=\frac{1}{\sqrt{NV}}\sum_n\operatorname{Tr}d(n),\qquad
\mathcal Q\eta_0=d_0,\quad \mathcal Qd_0=0.
$$

The simultaneous constraints `eta_0=d_0=0` are gauge invariant and stable
under the scalar charge. They remove one Grassmann generator from the
original `16 N^2 V`. The remaining number is odd:

$$16N^2V-1\in2\mathbb Z+1.$$

The action has even Grassmann degree. Its exponential therefore has no
coefficient in the odd top degree. Its Berezin integral vanishes
identically at every value of the remaining bosonic variables. Deleting
this pair alone cannot produce a nonzero partition function.

This deletion also removes the term that controlled the common radial
direction. For spatially constant commuting normal links, the curvature
and backward difference vanish. The site auxiliary source is a common
multiple of the identity. Its component orthogonal to the deleted
direction vanishes at every common link norm, so the remaining bosonic
action has an unbounded zero-action family. This statement is a loss of
the given coercivity estimate; flat directions alone do not prove
divergence of a supersymmetric matrix integral.

## 2. Also fixing the total link norm does not repair the normalization

Write `s` for the total squared link norm, and write its scalar-charge
variation explicitly as

$$
s=\sum_{n,a}\operatorname{Tr}\mathcal U_a(n)\overline{\mathcal U}_a(n),
\qquad
\mathcal Qs=\sum_{n,a}\operatorname{Tr}\psi_a(n)\overline{\mathcal U}_a(n),
\qquad \mathcal Q^2s=0.
$$

The global component of the auxiliary source in the original action is

$$
X_0=\frac{\kappa}{\sqrt{NV}}(s-5NV),\qquad
\mathcal QX_0=\frac{\kappa}{\sqrt{NV}}\mathcal Qs.
$$

Let `S_rest` be the original action with the global pair set to zero;
all other site trace modes and all other fields are retained. Orthogonality
of the global identity direction and telescoping of the backward difference
give the exact decomposition

$$
S_\kappa=S_{\rm rest}
 +\frac{N}{2\lambda}\left(d_0X_0-\frac12d_0^2\right)
 -\frac{N\kappa}{2\lambda\sqrt{NV}}\eta_0\mathcal Qs.
$$

Choose the Berezin ordering with `eta_0` integrated first. Normalize the
one-dimensional auxiliary Gaussian so that its integral is one at
`X_0=0`. The two elementary integrations are

$$
\int d\eta_0\,
 \exp\!\left(\frac{N\kappa}{2\lambda\sqrt{NV}}\eta_0\mathcal Qs\right)
=\frac{N\kappa}{2\lambda\sqrt{NV}}\mathcal Qs,
$$

$$
\sqrt{\frac{N}{4\pi\lambda}}
\int_{\mathbb R}dy_0\,
 \exp\!\left[-\frac{N}{4\lambda}y_0^2
             -\frac{iN}{2\lambda}X_0y_0\right]
=\exp\!\left[-\frac{\kappa^2(s-5NV)^2}{4\lambda V}\right].
$$

For each positive real `r`, define the reduced fixed-norm integral

$$
J(r)=\int \delta(s-r)\,(\mathcal Qs)\,e^{-S_{\rm rest}}
\,D(\text{remaining fields}).
$$

The delta function for the odd constraint `Q s=0` is exactly the insertion
`Q s`. Thus this is the natural constrained integral for
`eta_0=d_0=0`, `s=r`, `Q s=0`. All these constraints are scalar-charge
stable. The radial insertion itself obeys the distributional identity

$$
\mathcal Q\big[\delta(s-r)\mathcal Qs\big]
=\delta'(s-r)(\mathcal Qs)^2=0.
$$

The remaining bosonic link integration is over a compact sphere;
the remaining auxiliary variables have Gaussian integrals. The resulting
function `J(r)` is continuous for `r>0`.

Use the same normalized global auxiliary Gaussian convention for the
signed radial measure of the original regulator; changing that convention
only multiplies its zero measure by a fixed nonzero constant. It is exactly

$$
d\mu(r)=
\frac{N\kappa}{2\lambda\sqrt{NV}}
\exp\!\left[-\frac{\kappa^2(r-5NV)^2}{4\lambda V}\right]
J(r)\,dr.
$$

The established radial-marginal theorem gives `mu=0`. The displayed
prefactor is nonzero for every positive `kappa`, `lambda`, `N`, `V` and
every finite `r`. Continuity therefore implies

$$\boxed{J(r)=0\quad\text{for every }r>0.}$$

This excludes both deleting the global trace doublet by itself and the
natural compact fixed-norm reduction obtained by deleting its radial
partner as well. Arbitrary nonsingular changes of the induced constrained
measure are not included in this statement; they must separately satisfy
the scalar Ward identity.

## 3. Stable charge-exact deformations cannot change zero into nonzero

Let a smooth one-parameter family of actions satisfy

$$S_t=S_\kappa+t\mathcal Q R,\qquad 0\le t\le1,$$

where `R` is an odd gauge-invariant insertion. Assume the same scalar
charge and integration cycle, no boundary term in its Ward identity, and
a common integrable bound sufficient for differentiation for the complete
interval. Then

$$
\frac{d}{dt}Z_t=-\int(\mathcal QR)e^{-S_t}
=-\int\mathcal Q\big(R e^{-S_t}\big)=0,
\qquad Z_1=Z_0=0.
$$

The same differentiation proves constancy for any parameter-independent
scalar-charge-closed insertion for which these bounds hold. Its integral
is zero throughout this path if its integral at the starting regulator is
zero, as already proved for the polynomial class. A nonzero prescription therefore
must change at least one hypothesis: the charge, the integration geometry,
the field content, a non-exact part of the action, or the behavior at a
singular/nonconvergent point of a deformation. Adding a smooth convergent
charge-exact regulator within this class is insufficient.

## 4. Nonlinear determinant-one link transformations: a partial repair

A determinant-one complex link can consistently carry a traceless site
fermion with the nonlinear transformation

$$
\mathcal QU=\psi U,\qquad \mathcal Q\psi=\psi^2,
\qquad \operatorname{Tr}\psi=0.
$$

Graded matrix multiplication gives

$$
\mathcal Q^2U=(\mathcal Q\psi)U-\psi(\mathcal QU)=0,
\quad
\mathcal Q^2\psi=\psi^2\psi-\psi\psi^2=0,
\quad
\operatorname{Tr}\psi^2=0,
$$

$$\mathcal Q\det U=(\det U)\operatorname{Tr}(U^{-1}\psi U)=0.$$

Under a gauge transformation, the link has independent endpoint actions
and `psi` has the adjoint action at its starting point. These laws are
compatible. This avoids the familiar failure of imposing an ordinary
trace constraint on a fermion with two independent endpoint actions.

It does not yet reduce the other multiplets of the existing twisted
action. To see the obstruction for the two-form, identify its two-endpoint
fiber with a site fiber using a barred, scalar-charge-inert path. The
original variation `Q chi = -bar F` becomes the difference of the identity
and a barred plaquette holonomy. Determinant one does not make this
difference traceless. For example,

$$
\det\begin{pmatrix}2&0\\0&1/2\end{pmatrix}=1,
\qquad
\operatorname{Tr}\left[
\begin{pmatrix}1&0\\0&1\end{pmatrix}
-\begin{pmatrix}2&0\\0&1/2\end{pmatrix}\right]=-\frac12.
$$

Thus a traceless site-valued two-form is not preserved by that same
curvature transformation. A Lie-algebra-valued logarithmic curvature
would require a new Bianchi identity and a new proof for the closed action
term. It is not supplied by the determinant-one link calculation.

The standard linear-link trace-removal problem is discussed in
Catterall–Jha–Giedt, [arXiv:1808.04735](https://arxiv.org/abs/1808.04735),
Sec. I. The auxiliary-field deformation underlying this regulator is from
Catterall–Schaich, [arXiv:1505.03135](https://arxiv.org/abs/1505.03135),
Sec. 3.1. Neither reference is being cited as proving the shell identity
above; that identity follows from the repository's radial-marginal
theorem and the displayed exact integrations.
