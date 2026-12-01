# Conditional restoration in the actual four-dimensional SU(2) theory

**Proved here:** the complete physical local counterterm and Ward-insertion
classification at the relevant dimensions, including an exact SU(2)-specific
vanishing of every cubic-gluino spinor. **Conditional conclusion:** a continuum
limit with the composite-insertion bounds stated below has a conserved
renormalized supersymmetry current. The bounds and the continuum limit are
not established by this calculation.

This concerns the compact fundamental-admissible regulator with one adjoint
Majorana gluino. It also applies to a smooth plaquette weight supported inside
that domain, provided the same hypotheses hold. It is not a statement about
the separate constant-mode integral or a different supersymmetric theory.

The accompanying [exact certificate](symmetry_certificate.py) uses rational
and algebraic arithmetic, the full signed-permutation group of four
Euclidean axes, the Clifford algebra, and the exterior algebra of twelve
gluino generators. Its [recorded result](symmetry_certificate.json) is
reproduced by `python symmetry_certificate.py`.

## 1. Complete physical action counterterms

Use the repository's Majorana field $\chi_a$, charge-conjugation matrix
$C$, Clifford matrices $\gamma_\mu$, gauge curvature $F_{\mu\nu}$,
and adjoint covariant derivative $D_\mu$. The subscript $a$ is a spinor
index. The engineering dimensions of the gauge potential, curvature,
gluino and derivative are respectively $1,2,3/2,1$. The color trace below
is the fundamental SU(2) trace. A counterterm is a local polynomial density,
considered modulo an integrated total derivative and a local field change.

Gauge invariance, all hypercubic axis permutations and reflections, and
Majorana reality leave precisely:

| Dimension | Density | Role |
|---|---|---|
| 0 | $1$ | Vacuum normalization |
| 3 | $\operatorname{tr}(\chi^T C\chi)$ | Real gluino mass |
| 4 | $\operatorname{tr}(F_{\mu\nu}F_{\mu\nu})$ | Gauge coupling and gauge-field normalization |
| 4 | $\operatorname{tr}(\chi^T C\gamma_\mu D_\mu\chi)$ | Gluino normalization |

The pseudoscalar mass and $\operatorname{tr}(F_{\mu\nu}\widetilde
F_{\mu\nu})$, where $\widetilde F$ is the orientation dual of the
curvature, are odd under a reflection. There is no invariant tensor of one
adjoint color index. Consequently a traced single curvature, a traced single
gluino and their covariant derivatives vanish. A gauge-potential mass is not
gauge invariant. Two curvatures already have dimension four; two gluinos
permit at most one derivative. Four gluinos have dimension six.

This exhausts the field content. The exact tensor calculation gives one
curvature-squared invariant, one allowed Majorana mass, and one kinetic
invariant. In particular hypercubic invariance introduces no additional
Lorentz-violating dimension-four coefficient. Reflection invariance is a
symmetry assumption; it does not imply reflection positivity.

The continuum chiral generator acts as

$$
\chi_a\longmapsto \mathrm i(\gamma_5)_a{}^b\chi_b,
\qquad
\operatorname{tr}(\chi^T C\chi)
\longmapsto-\operatorname{tr}(\chi^T C\chi).
$$

Thus an exact unbroken symmetry of the **action and its counterterm
prescription** forbids the mass coefficient. A state may spontaneously
break this symmetry; that does not authorize an explicit mass counterterm.
After nonsingular field normalizations the two remaining kinetic terms are
the massless pure vector-multiplet action. Their relative normalization is
a gluino field normalization, not another physical interaction: gauge
covariance fixes the gluino-gauge vertex to the same covariant derivative.

This is a classification about the specified zero-topological-angle branch.
Reflection invariance of the global weight also permits a separate
topological angle $\pi$; it cannot select between those global choices.
The common Pfaffian orientation and zero angle of the native regulator
already make that choice. Vacuum normalization does not establish a
supersymmetric vacuum or a vanishing vacuum energy.

## 2. Complete physical current and breaking classification

For the following formulas, $\gamma_{\mu\nu\rho}$ denotes the
completely antisymmetrized product of three Clifford matrices, with factor
$1/6$. There are exactly two gauge-invariant dimension-$7/2$
vector-spinors:

$$
(\gamma_\nu)_a{}^b\operatorname{tr}(F_{\mu\nu}\chi_b),
\qquad
(\gamma_{\mu\rho\sigma})_a{}^b
       \operatorname{tr}(F_{\rho\sigma}\chi_b).
\tag{1}
$$

The usual supercurrent and its additional mixing current span this same
space. Their coefficients require renormalization; setting one of them to
its classical value is not justified by action counterterm counting.

The unique dimension-$7/2$ spinor is

$$
\frac12[\gamma_\mu,\gamma_\nu]_a{}^b
       \operatorname{tr}(F_{\mu\nu}\chi_b).
\tag{2}
$$

It is the possible mass insertion in a supersymmetry Ward identity. The
currents in (1) transform by $-\mathrm i\gamma_5$, whereas (2)
transforms by $+\mathrm i\gamma_5$. A chirally covariant local
renormalization prescription therefore forbids a coefficient multiplying
(2) in the divergence of (1), including a coefficient of order $1/a$,
where $a$ is now the lattice spacing rather than a spinor subscript.

There are four candidate one-gluino dimension-$9/2$ spinors before the
Bianchi identity, two from $F D\chi$ and two from $(D F)\chi$.
The Bianchi identity removes the completely antisymmetric derivative of
the curvature, leaving precisely

$$
\begin{aligned}
&(\gamma_\nu)_a{}^b
       \operatorname{tr}(F_{\mu\nu}D_\mu\chi_b),\\
&(\gamma_{\mu\rho\sigma})_a{}^b
       \operatorname{tr}(F_{\rho\sigma}D_\mu\chi_b),\\
&(\gamma_\nu)_a{}^b
       \operatorname{tr}((D_\mu F_{\mu\nu})\chi_b).
\end{aligned}
\tag{3}
$$

The divergence of the first current in (1) is the sum of the first and
third lines of (3). The divergence of the second current is the second
line, because its differentiated-curvature term vanishes by Bianchi.
The last line is a gauge-field equation-of-motion insertion, up to a
cubic-gluino term. The change-of-basis determinant from these three
operators to the two divergences and the equation insertion is exactly
one. Equation insertions give contact terms; they must be retained when
operator positions coincide.

### The SU(2)-specific cubic calculation

Let $T^1,T^2,T^3$ be the fundamental generators normalized by
$\operatorname{tr}(T^iT^j)=\delta^{ij}/2$. Their symmetric cubic color
invariant vanishes:

$$
\operatorname{tr}\bigl(T^i\{T^j,T^k\}\bigr)=0.
\tag{4}
$$

The only cubic invariant color tensor is antisymmetric. Since
$C^T=-C$, Grassmann antisymmetry makes
$\chi^{jT}C\chi^k=\chi^{kT}C\chi^j$. It follows immediately that

$$
\operatorname{tr}(T^iT^jT^k)\,
\chi^i_a\bigl(\chi^{jT}C\chi^k\bigr)=0.
\tag{5}
$$

For completeness this argument must also cover vector, axial-vector,
pseudoscalar and tensor Clifford contractions. Signed axis reflections
force the same Clifford-index subset on both contracted factors, and axis
permutations identify every subset of fixed size. There are exactly five
possibilities, of Clifford degrees zero through four. The exact exterior
calculation gives zero for **every coefficient in all five spinors**.
Equivalently the four-dimensional Fierz relations reduce the scalar,
pseudoscalar, vector, axial-vector and tensor contractions to the ratios
$(1,-1,0,-4,0)$; (5) sets the remaining scalar to zero.

Hence there is no independent gauge-invariant dimension-$9/2$
supersymmetry breaking in SU(2), modulo current divergences and equations
of motion. This is a local operator statement at arbitrary fields, not the
on-shell lattice vertex identity in `n1/three_gluino_ward.md`. Suzuki's
Eq. (4.19) and Appendix A independently identify the same SU(2)
simplification. His general-group all-orders perturbative proof also
eliminates the otherwise allowed cubic insertion and relates the two mass
subtractions; it is not a nonperturbative convergence theorem.
[Suzuki, arXiv:1202.2598](https://arxiv.org/abs/1202.2598).

## 3. What exact Majorana Ginsparg-Wilson chirality says

The native operator satisfies

$$
\gamma_5D+D\gamma_5=aD\gamma_5D,
\quad D^\dagger=\gamma_5D\gamma_5,
\quad (CD)^T=-CD.
$$

The full transpose includes position and color. The exact symmetric
Majorana axial generator is $\gamma_5(1-aD/2)$, since

$$
\begin{aligned}
&[\gamma_5(1-aD/2)]^TCD
       +CD\gamma_5(1-aD/2)\\
&\hspace{1cm}=C(\gamma_5D+D\gamma_5-aD\gamma_5D)=0.
\end{aligned}
\tag{6}
$$

Consequently the exponential with any constant axial angle preserves the
quadratic action. If the reconstructed real rank-three bundle is the
adjoint of an SU(2) bundle, and $Q$ is that bundle's integer instanton
number, the adjoint index is $4Q$. The Berezin Jacobian is then exactly

$$
\exp\!\left[-\mathrm i\alpha\,
 \operatorname{Tr}\bigl(\gamma_5(1-aD/2)\bigr)\right]
 =\exp(-4\mathrm i\alpha Q).
\tag{7}
$$

It equals one at $\alpha=\pi/2$. This is an exact anomaly-free lattice
change of variables whose physical continuum action is the chiral
$\mathbb Z_4$ generator.

The native cell-block zero-mode isomorphism identifies the lattice index
with the reconstructed continuum index. The separate
[lift and separated-chirality proof](separated_chirality.md) proves that
the native reconstructed SO(3) bundle is the adjoint of a reconstructed
fundamental SU(2) bundle when the fundamental plaquette norm is at most
$1/200000$, with the native curvature/locality thresholds also retained.
Its explicit comparison of transition functions has error at most
$11979/25000<1/2$, so the associated weighted fiber maps are
invertible. This proves the four-divisibility needed in (7) on that
strengthened domain. Real-representation antiunitarity alone only gives
an even index, which is insufficient.

There is nevertheless an algebraic distinction on bare Majorana fields:

$$
[\gamma_5(1-aD/2)]^2
       =1-\frac{a^2}{4}D^\dagger D.
\tag{8}
$$

It need not be one. For the native one-axis free kernel at dimensionless
momentum $2\pi/3$, in unit lattice spacing,

$$
D=\frac32+\frac{\mathrm i\sqrt3}{2}\gamma_1,
\qquad [\gamma_5(1-D/2)]^2=\frac14,
\qquad
\left[\exp\!\left(\frac{\mathrm i\pi}{2}
                  \gamma_5(1-D/2)\right)\right]^4=-1.
\tag{9}
$$

Thus this symmetric finite transformation is not literally an order-four
action on all bare lattice modes. No nonlocal redefinition is needed for
(6)–(7). The general infinitesimal
Ginsparg-Wilson symmetry is due to
[Lüscher, arXiv:hep-lat/9802011](https://arxiv.org/abs/hep-lat/9802011).

### Exact ordinary chiral selection at separated fermion sites

There is a stronger statement for this Gaussian Majorana regulator, which
avoids assigning an order-four group law to the bare transformation.
Fix a gauge configuration and use its **unnormalized** Berezin functional,
so the argument also applies when the Dirac operator has zero modes.
Let a polynomial insertion contain at most one gluino factor at each
site; its gauge-link coefficients can be arbitrary. The exact infinitesimal
identity is

$$
\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}\,
   \delta_{\gamma_5(1-D/2)}\mathcal O
 =\operatorname{ind}(D)
   \int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}\mathcal O,
\tag{12}
$$

in unit lattice spacing. Here $\delta$ means the derivation replacing
each gluino by the displayed matrix times that gluino, with no imaginary
unit in its infinitesimal parameter. The difference from the ordinary
$\gamma_5$ derivation has a factor $D\chi$. Grassmann integration
by parts gives the exact equation insertion

$$
\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
   (CD\chi)_i\,\mathcal P
 =\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
   \frac{\partial\mathcal P}{\partial\chi_i}.
\tag{13}
$$

The index $i$ combines a site, color and spinor index; the derivative is
a left Grassmann derivative. The matrix $C$ has support only at the
same site. After replacing one gluino in $\mathcal O$, the remaining
polynomial contains no gluino at that site, so its contribution from
$D\chi$ is zero by (13). Thus (12) holds with the **ordinary**
$\gamma_5$ derivation. Applying this identity repeatedly retains the
distinct-site property and exponentiates to

$$
\int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}
  \mathcal O(e^{\mathrm i\alpha\gamma_5}\chi,U)
 =e^{\mathrm i\alpha\operatorname{ind}(D)}
  \int\!\mathrm d\chi\,e^{-\chi^TCD\chi/2}\mathcal O(\chi,U).
\tag{14}
$$

At $\alpha=\pi/2$, the multiplier is exactly one whenever
$\operatorname{ind}(D)\in4\mathbb Z$. Integration over the gauge
links preserves the identity for any gauge weight. This proves exact
ordinary $\mathbb Z_4$ covariance of separated elementary-gluino
correlators, including gauge-invariant point-split observables joined by
parallel transports. It uses neither inverse Dirac matrices nor a
nonzero fixed-background Pfaffian.

Products with two gluinos at the same site have contact terms in (13).
Provided local renormalized coincidence limits exist, their distributional
extensions can respect the finite four-element symmetry by averaging the
extensions over its four actions. This does not construct the extensions
or bound their divergent coefficients. It confines the remaining chiral
issue to local composite renormalization, rather than to an absent
order-four group law for (6).

The independent coefficient replay [chiral_selection.py](chiral_selection.py)
checks 625 separated monomials in each of two singular finite
Ginsparg-Wilson matrices, with indices four and two. Both vacuum Berezin
integrals are zero. In the index-four case a separated four-gluino
integral equals $-16$; a coincident six-gluino integral equals $8$,
with ordinary axial charge two and exact axial charge four. The missing
contact contribution is $16$. In the index-two case twelve nonzero
separated monomials are odd under the ordinary $\mathbb Z_4$
generator. These are finite algebraic tests of the identities and their
hypotheses. The geometric lift is supplied by the separate proof just
linked, using the existing reconstruction as input.

## 4. Antifields and coincident insertions

The physical action list does not classify a source-dependent quantum
master action. Introduce the usual gauge ghost, the constant commuting
Majorana supersymmetry ghost, and the constant odd translation ghost. Their
dimensions are $0,-1/2,-1$, respectively. Gauge-potential, gluino and
gauge-ghost antifields have dimensions $3,5/2,4$, with ghost numbers
$-1,-1,-2$. These values follow by requiring their couplings to the
corresponding symmetry variations to have dimension four and ghost number
zero.

In the minimal gauge-covariant source sector the additional supersymmetry
vertices allowed by dimension and the listed discrete symmetries are:

| Source content | Number of independent spacetime tensors before the master identity |
|---|---:|
| Gauge-potential antifield, supersymmetry ghost, gluino | 1 |
| Gluino antifield, curvature, supersymmetry ghost | 1 |
| Gauge-ghost antifield, two supersymmetry ghosts, gauge potential | 1 |
| Two gluino antifields, two supersymmetry ghosts | 2 |

The last line consists of vector and antisymmetric-tensor bilinear
contractions of the commuting spinors. Its two coefficients are allowed by
the discrete symmetries; the master identity fixes their appropriate
combination. The exact certificate counts these primitive tensors but
does **not** certify the quantum master identity. Ordinary gauge and
translation source vertices, field/coupling redefinitions, and the
nonminimal antighost/multiplier doublet must also be included. In the
gauge-invariant Ward identities no nonperturbative gauge-fixing measure is
being assumed.

The gluino-antifield square is essential because the algebra closes on the
gluino equation. Source vertices also carry the contact terms of current
insertions. Independent gauge and gluino field renormalizations induce
independent source renormalizations. For example, their linear
field normalizations multiply the gauge-antifield–ghost–gluino vertex by
the ratio of the two field-normalization factors. There is no reason to
hold that vertex at its classical value.

The erratum of Maggiore–Piguet–Wolf explicitly corrects the contrary
claim: gauge and gluino anomalous dimensions in Wess–Zumino gauge need
not coincide, and linear supersymmetry source vertices can receive
radiative corrections. Their extended gauge/supersymmetry algebraic
renormalization theorem is perturbative.
[Maggiore–Piguet–Wolf, arXiv:hep-th/9507045, including the erratum](https://arxiv.org/abs/hep-th/9507045).

## 5. Conditional nonperturbative statement

**Theorem.** Consider a sequence of the above four-dimensional regulators
with lattice spacing tending to zero and physical size fixed or tending to
infinity. Suppose all of the following hold.

1. The normalized gauge-invariant correlation functions have a local,
   nontrivial continuum limit with this field content. Renormalized
   products and the two currents in (1) exist as distributions. The
   physical counterterm theorem is a genuinely nonperturbative local
   power-counting theorem with the operator content of Sections 1–2.
2. The native index belongs to $4\mathbb Z$, as proved on the
   strengthened fundamental domain in Section 3. The renormalized
   coincidence limits respect the ordinary chiral $\mathbb Z_4$
   covariance that (14) already proves for separated fermion sites.
3. A local supersymmetry change of variables gives a Ward identity whose
   breaking, after all lower-dimensional mixings and contact terms are
   subtracted, has a remainder $a\mathcal R_a$. For every fixed smooth
   compactly supported test spinor $f$ and fixed renormalized multilocal
   insertion $\mathcal O_a$ with separated support, there are numbers
   $K_{f,\mathcal O}<\infty$ and $\eta>0$, independent of cutoff and
   physical volume, such that
   $$
   \left|a^4\sum_x f(x)
          \left\langle a\mathcal R_a(x)\mathcal O_a\right\rangle\right|
       \le K_{f,\mathcal O}a^\eta.
   \tag{15}
   $$
   The same estimate includes errors in local current improvement and
   reconstruction of the continuum chiral transformations. The current
   normalization has a finite, nonzero physical limit.
4. Every integration-by-parts boundary flux vanishes, or has the same
   vanishing bound as (15).

Then a renormalized linear combination of the two currents in (1)
obeys, as a distribution away from the insertion positions,

$$
\partial_\mu\left\langle
       S^{\mathrm{ren}}_{\mu a}(x)\,\mathcal O\right\rangle=0.
\tag{16}
$$

**Proof.** The possible dimension-$7/2$ mass insertion has the wrong
discrete chiral transformation and is absent. Section 2 exhausts the
dimension-$9/2$ physical insertions. Its two derivative terms redefine
the current. The remaining equation insertion is a contact term and
vanishes away from the support of $\mathcal O$. All cubic-gluino
spinors vanish by (4)–(5) and the exact Clifford calculation. The only
remaining term tends to zero by (15); hypothesis 4 removes the boundary
flux. Distributional convergence permits passing the divergence to the
limit. This proves (16).

This argument is nonperturbative **conditional on its analytic
hypotheses**. It does not infer (15) from the positive power of lattice
spacing in the classical expansion.

For the full supersymmetry Ward identity, impose the corresponding
convergence and bounds also when supports meet, retaining the local
source counterterms of Section 4. The limiting contact transformations
must be normalized to the gauge-covariant variations of the gauge
potential and gluino. Their two possible tensors are precisely the first
two lines of the source table. With consistent double-insertion/contact
identities, the graded commutator closes on translations modulo gauge
transformations and field equations. On gauge-invariant observables this
is the ordinary four-dimensional $\mathcal N=1$ algebra.

A unitary Hilbert-space realization additionally requires positive
Euclidean reconstruction and energy/domain bounds for the integrated
currents. A conserved-current relation at separated points alone does
not establish those facts, the contact algebra, or an unbroken
supersymmetric vacuum. Those conclusions are not hidden in the word
“continuum limit.”

### Hard and smooth admissibility weights

A hard domain restriction produces a boundary term when the link variation
has a nonzero normal component. Gauge invariance of the domain does not
imply invariance under supersymmetry. The finite-volume native positivity
argument does not set this flux to zero.

Alternatively extend a smooth plaquette weight by zero outside its
admissible support, and require it and its derivatives to vanish at the
support boundary. If the remaining differentiated density is integrable,
integration by parts over the full compact link group has no boundary
flux. This makes hypothesis 4 exact. Differentiating the smooth weight
still contributes an interior local supersymmetry-breaking insertion;
it is part of $\mathcal R_a$ after mixing subtraction. Its continuum
bound remains to be proved. One should differentiate the density itself,
rather than divide by a weight that is zero at its support boundary.

## 6. Precisely what has been reduced

With the stated symmetries, a Wilson-type regulator has one physical
supersymmetry-breaking relevant parameter: the real gluino mass. An
appropriately inherited exact chiral symmetry removes it. For SU(2), the
local physical marginal Ward-breaking quotient is zero by an exact
finite calculation. This substantially restricts the possible obstruction.

The unresolved mathematical content is the nontrivial continuum measure,
the local composite-mixing theorem, the uniform bound (15), contact/source
control, and positive reconstruction with the needed current domains.
Neither asymptotic series to all loop orders nor finite-volume Pfaffian
positivity provides these assertions.
