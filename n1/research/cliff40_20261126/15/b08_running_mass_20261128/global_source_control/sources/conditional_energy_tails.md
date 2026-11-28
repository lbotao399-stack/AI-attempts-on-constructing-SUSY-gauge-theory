# Original source-weighted conditional energy tails and their exact boundary

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/admissible_weak_coupling`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Immutable input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

This note proves new conditional estimates for the original full lattice
law. It does not prove the actual Ward endpoint ratios or a tuned mass.
The quadratic expansion at the actual staple minimum, the complete
normed-vector extension and the all-link union corollary were contributed
by `/root`. Separate review must check those contributions as well as
the remaining calculation.

All original links, four spinor components, three colors, Majorana source
coefficients and the antiperiodic seam remain. The auxiliary absolute
coefficient law is used only for estimates; the signed physical partition
is never replaced by its absolute counterpart.

## 1. Exact source degree and the conditional law

Keep the original action

\[
S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p),
\qquad \beta=4/g^2.
\tag{1}
\]

With every link except one fixed, let `p(U)` be any original coordinate
Pfaffian minor. The full degree theorem in [1, section 1] makes this a
possibly complex polynomial of quaternion degree at most four. It is not
a restriction to one color or spinor. The complete two-oriented Majorana
hops combine into one rank-two spin factor. Each of its two complete
three-color Grassmann exponentials is affine in the adjoint rotation because its second minors
are cofactors and its determinant is one. Multiplying both factors gives
degree at most two in the adjoint rotation, hence four in the quaternion.
Every coordinate extraction from the full exponential retains that bound,
including through physical kernels. This improves the earlier safe
degree-24 estimate [2]; both describe the complete physical field.

The conditional law in this section is exactly

\[
\frac{|p(U)|e^{-S_W(U)/g^2}\,dU}
 {\int |p(V)|e^{-S_W(V)/g^2}\,dV}.
\tag{2}
\]

Only exteriors with nonzero conditional normalization are used. An exterior
with zero normalization has zero marginal measure in the original
absolute-coefficient law. There is no division on that set.

For the complete source polynomial of local four-leaf clover currents,
an even coefficient with `2k` current insertions has quaternion degree at
most `4+2k` in each separate link. Each clover leaf uses that link at most
once, and both a fundamental link and its inverse are linear in its four
real quaternion coordinates. A coefficient multiplies the complete
coordinate minors by `2k` such rows. Summing all leaves and all coordinate
minors cannot increase the degree. This holds for `N>=6`, including repeated
current sites and coincident source tags. Odd coefficients vanish by the
original Gaussian parity. No even source degree is discarded.

In particular, the actual two-current amplitudes, and each term of their
centered time differences, have degree at most six. A current containing
additional transport factors, a further gauge polynomial, or other source
contacts requires its actual additional link degree. The exponent fifteen
below is not asserted for arbitrary gauge-dependent source rows.

The same estimates hold for a polynomial with values in any fixed finite
normed source-coefficient space. Apply its exact vector-valued Legendre
interpolation first, then the triangle inequality for the norm. Every
coefficient bound and every integral estimate below is unchanged; no
factor counts the number of source outputs. In particular, the complete
raw-coordinate Majorana source vector, including every coordinate minor,
has degree four. The complete tensor of two-clover-current coefficients,
with every spinor output retained, has degree six. The full source
polynomial of `q` four-spinor clover currents, including all its subsets,
has degree at most `4+4q`, so (9) applies with `k=2q`. A fixed weighted
Euclidean exterior norm is included by applying the weights before
interpolation. Conditioning a norm-weighted law divides only by its
nonzero conditional integral; its zero-normalizer exteriors again have
zero marginal measure.

## 2. A whole-group lower bound from the exact polynomial degree

Center the original stereographic chart [1] at any `U_*`:

\[
U(z)=U_*\left[
\frac{1-|z|^2}{1+|z|^2}I+
\frac{2iz\cdot\sigma}{1+|z|^2}\right],
\qquad dU=\frac4{\pi^2}(1+|z|^2)^{-3}\,d^3z.
\tag{3}
\]

First take the quaternion-degree-four case. The polynomial
`(1+|z|^2)^4 p(U(z))` has total degree at most eight. Its tensor Legendre
expansion on `[-r,r]^3`, `0<r<=1`, contains precisely indices with
`i+j+ell<=8`. Orthogonality gives an upper bound for each coefficient by

\[
\frac{(2i+1)(2j+1)(2\ell+1)}{8r^3}
\int_{[-r,r]^3}(1+|z|^2)^4|p(U(z))|\,d^3z.
\tag{4}
\]

The sum of absolute monomial coefficients of `P_i(z/r)` is at most
`3^i r^{-i}`. This follows directly from the full three-term Legendre
recurrence, starting with `P_0=1`, `P_1=z/r`: the induction step is bounded
by `2*3^i+3^(i-1)<=3^(i+1)`. Therefore the total absolute coefficient
sum of the degree-eight polynomial is at most

\[
\frac{42908941}{8r^{11}}
\int_{[-r,r]^3}(1+|z|^2)^4|p(U(z))|\,d^3z,
\tag{5}
\]

where the entire finite sum, not selected monomials, is

\[
\sum_{i+j+\ell\le8}
(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell}
=42908941.
\tag{6}
\]

For every real `z` and every monomial of total degree at most eight,
`|z^alpha| <= (1+|z|^2)^4`. Thus the coefficient sum bounds
`sup_U |p(U)|` on the entire group. The missing stereographic point follows
by continuity. No localization assumption on the polynomial is made.
Multiplying (5) by the exact Haar factor, with `1+|z|^2<=4` on the cube,
proves

\[
\boxed{
\int_{[-r,r]^3}|p(U(z))|\,dU
\ge\frac{r^{11}}{21969377792\pi^2}\sup_U|p(U)|.
}
\tag{7}
\]

For degree six, repeat the complete calculation with
`(1+|z|^2)^6p(U(z))`, total degree twelve. The exact replacements are

\[
\sum_{i+j+\ell\le12}
(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell}=20786783275,
\]
\[
\boxed{
\int_{[-r,r]^3}|p(U(z))|\,dU
\ge\frac{r^{15}}{170285328588800\pi^2}\sup_U|p(U)|.
}
\tag{8}
\]

The same proof for a complete `2k`-current coefficient replaces the integer
denominator in (7) by

\[
\frac{4^{7+2k}}{32}
\sum_{i+j+\ell\le8+4k}
(2i+1)(2j+1)(2\ell+1)3^{i+j+\ell},
\tag{9}
\]

and the power eleven by `11+4k`. Formula (9) covers every nonzero even
coefficient of the finite complete clover-current family with its actual
degree retained. It assumes no positivity of the coefficient.

## 3. Exact Wilson staple minimum and the sharpened tail

The sum of the six oriented fundamental staples is a real quaternion.
Write it as `h U_*^{-1}`, with `0<=h<=6`; if it vanishes, choose any
`U_*`. These are only coordinates for the unchanged six-plaquette action.
The varying part of that action is

\[
24-2\operatorname{Re}\operatorname{tr}_{\mathbf2}
 (U hU_*^{-1}).
\]

Its minimum is attained at `U=U_*`. In chart (3), its exact excess is

\[
S_W(U(z))-\min_V S_W(V)
=\frac{8h|z|^2}{1+|z|^2}
\le144r^2\qquad (|z_j|\le r).
\tag{10}
\]

The coordinator's choice

\[
r=\min\{1,g/12\}
\tag{11}
\]

makes the Boltzmann factor on this cube at least
`e^(-1) exp[-min S_W/g^2]`. Combining this with (7), and bounding the
numerator of (2) on an action-excess event by its exact exponential,
gives for every `s>=0`

\[
\boxed{
\Pr_{|p|}\!\left(
S_W(U)-\min_V S_W(V)\ge s\mid\text{all other links}
\right)
\le\min\!\left\{1,
21969377792 e\pi^2\max\{1,12/g\}^{11}e^{-s/g^2}
\right\}.
}
\tag{12}
\]

For every complete original two-current coefficient, the bound is

\[
\boxed{
\min\!\left\{1,
170285328588800 e\pi^2\max\{1,12/g\}^{15}e^{-s/g^2}
\right\}.
}
\tag{13}
\]

The complete higher-source version uses (9) and power `11+4k`.
There is no volume, exterior-field, mass, or sign-ratio factor in these
conditional estimates. They hold for arbitrary real masses, including
negative masses, whenever the original absolute coefficient is nonzero.

On the prescribed `g_N^2=K_0/log N`, equation (12) reads exactly

\[
\min\!\left\{1,
21969377792 e\pi^2
\max\!\left\{1,12\sqrt{\frac{\log N}{K_0}}\right\}^{11}
N^{-s/K_0}\right\}.
\tag{14}
\]

This is a source-weighted local action-excess estimate. Its event is not
the event that the original plaquette is close to the identity.

The union bound over all `4N^4` original links, in the same full
norm-weighted source law, now gives

\[
\boxed{
\Pr\!\left(\max_e
 [S_W(U)-\min_{V_e}S_W(U_{e\leftarrow V_e})]\ge s\right)
\le\min\!\left\{1,
87877511168 e\pi^2
\max\!\left\{1,12\sqrt{\frac{\log N}{K_0}}\right\}^{11}
N^{4-s/K_0}\right\}.
}
\tag{14a}
\]

Here `U_{e<-V_e}` means replacing only the specified link in the action
comparison; the probability law still integrates every original link.
For fixed `s>4K_0`, this upper bound tends to zero. The complete
two-current tensor version uses constant `681141314355200 e pi^2` and
power fifteen. No statistical independence is used. For the complete
`q`-current exterior norm, the constants come from (9) with `k=2q` and
power `11+8q`. Thus all fixed finite source degrees have the same strict
threshold `s>4K_0` in this conclusion.

## 4. Joint conditional events without independence of the physical law

If a specified set of links has no two members in the same plaquette,
the one-link action excess at one member does not depend on the link
value at any other member. Condition on all links except one member in
the original absolute-coefficient law. The indicators for the other
events are measurable under this conditioning. Apply (12), then repeat.
For distinct non-plaquette-sharing links, the bound for the simultaneous
events is the product of their displayed one-link bounds. The polynomial
weight need not factor, and no independence is assumed.

Each link shares a plaquette with at most eighteen other links. Any
specified set of `j` links therefore contains a non-plaquette-sharing
subset of size at least `ceil(j/19)`, by greedy coloring. For a common
threshold, the one-link bound in (12), raised to `ceil(j/19)`, bounds the
event at all `j` specified links. The same statement holds with (13), or
with the complete source degree (9). This argument is valid on both odd
and even tori and includes all temporal boundary links.

## 5. A full positive-mass one-link Pfaffian comparison

For `m>0`, the original accretivity identity [3] implies
`||D_W(m)^{-1}||<=1/m` on every compact gauge field. The original
charge-conjugation congruence in [5, section 1] makes the full oriented
Pfaffian real on every compact field, including the real thermal seam.
Its leading coefficient in mass is positive one. Reality, the absence
of zeros for `m>0`, and continuity from positive large mass therefore
make this original orientation strictly positive throughout `m>0`.

Changing one link from `U_0` to `U` alters only the two complete oriented
hops between its endpoints. The adjoint difference has rank at most two
and norm at most two. Each original spin factor `(1±gamma_mu)/2` has rank
two, and both factors remain. Hence the full update has

\[
\operatorname{rank}[D_W(m;U)-D_W(m;U_0)]\le8,
\qquad
\|D_W(m;U)-D_W(m;U_0)\|\le2.
\tag{15}
\]

The two off-diagonal blocks have disjoint endpoint inputs and outputs;
their joint norm is their maximum, not their sum. The antiperiodic seam
changes signs but neither rank nor norm. This is a rank calculation in
the entire physical matrix, not a replacement by an eight-mode theory.

In the exact determinant ratio, at most eight eigenvalues differ from
one, and each has modulus at most `1+2/m`. Taking the positive Pfaffian
square root, then interchanging the two links, proves

\[
\boxed{
(1+2/m)^{-4}\le
\frac{w_m(U)}{w_m(U_0)}
\le(1+2/m)^4,
\qquad m>0.
}
\tag{16}
\]

This is independent of volume and every fixed exterior. No analogous
nonzero-denominator assertion is made at negative mass.

## 6. Two explicit original-field limits of the concentration inference

First fix the link at the origin in direction zero. Set all other links
to the identity except the three parallel links with bases `+e_1`,
`+e_2`, `+e_3`, which are `-I`. The parallel links at `-e_1`, `-e_2`,
`-e_3` remain `I`; these are six distinct links for `N>=6`.
The six actual staples are exactly three `I` and three `-I`. Their sum
vanishes. Thus the original conditional gauge action is constant for
every value of the varied link.

At the positive original endpoint `m=1/2592`, equation (16) gives the
uniform conditional Pfaffian ratio `5185^4`. In normalized Haar measure,
the angle interval `[pi/3,2pi/3]` has measure

\[
\frac2\pi\int_{\pi/3}^{2\pi/3}\sin^2u\,du
=\frac13+\frac{\sqrt3}{2\pi}>\frac13.
\]

On this interval `||I-Ad U||>=sqrt(3)`. Therefore the actual positive-mass
conditional law, for this consistent exterior, satisfies

\[
\boxed{
\Pr_m(\|I-\operatorname{Ad}U\|\ge\sqrt3\mid\text{this exterior})
>\frac1{3\cdot5185^4}
=\frac1{2168284661551875},
}
\tag{17}
\]

at every positive coupling. This is not an assertion that this one
exterior has positive probability. For the nonempty open exterior
neighborhood where the staple norm is less than `g^2/8`, the total
conditional gauge-action oscillation is less than `g^2`; the lower bound
in (17) divided by `e` still holds. At positive mass that neighborhood
has positive physical marginal measure. No lower bound for its measure
as the coupling tends to zero is asserted.

Second, consider the full original periodic field for `6|N`:

\[
U_0(x)=\exp(i\pi x_1\sigma_3/3),
\qquad U_1(x)=U_2(x)=U_3(x)=I.
\tag{18}
\]

Its periodicity follows exactly from `exp(i pi N sigma_3/3)=I`.
Every oriented `01` plaquette is `exp(-i pi sigma_3/3)`; all other
plaquettes are `I`. All four original clover leaves in the `01` plane
coincide, so the full clover is `-i sqrt(3) sigma_3/2`, not zero.
Consequently,

\[
S_W=2N^4,\qquad
\|I-\operatorname{Ad}U_{01}\|=\sqrt3.
\tag{19}
\]

For every link in directions zero or one, the original six staples,
after multiplication by that link, sum to
`[4+2 cos(pi/3)]I=5I`. In directions two and three they sum to `6I`.
Each link is therefore exactly its conditional action minimizer.
All local action excesses in (12) vanish simultaneously on this actual
nonflat field. Every spinor and color remains in its Wilson operator,
with the original thermal seam.

For any positive threshold, sufficiently small full-link neighborhoods
of (18) have all conditional excesses below that threshold while their
`01` plaquettes stay away from adjoint admissibility. Such neighborhoods
have positive Haar measure and positive physical measure at positive
mass. Their probabilities are not estimated here. Thus local-minimum
concentration, even at every link, does not imply global small plaquettes.

## 7. Negative-endpoint admissibility is a separate conditional input

Hernández–Jansen–Lüscher [4, equation (2.16) and appendix C] prove the
operator bound `A_0^dagger A_0 >= 1-30 epsilon` from unitary shifts and
the maximum plaquette commutator norm. Their argument is representation
independent and applies to the full adjoint shifts here; the thermal seam
is central and leaves all commutator estimates unchanged.

At `m=-1/2592`, if every original adjoint plaquette obeys

\[
\|I-\operatorname{Ad}U_p\|\le\frac1{155520},
\]

the triangle inequality in the mass shift gives

\[
\|D_W(-1/2592)\psi\|
\ge\left[\sqrt{1-1/5184}-1+1/2592\right]\|\psi\|
\ge\frac1{5184}\|\psi\|.
\tag{20}
\]

Hence the background inverse is bounded by `5184`. A sufficient
fundamental condition is `||I-U_p||<=1/311040`. These are restrictions
only in the stated background estimate, not changes to the integration.
The full physical rough complement is not removed. Equations (12)–(19)
do not show that this admissible set dominates the original source law.

## 8. Remaining physical supplier and verification scope

The new estimates concern the original conditional source polynomial and
the original link action. Their physical use still requires control of
the exterior law, plus the original absolute-to-signed normalization
where needed. They do not bound a longitudinal Ward numerator relative
to the actual current signal, identify an admissible crossing, or
construct masses whose Ward residual multiplied by `N` tends to zero.
The positive background inverse in (20) is not an assumed physical
mass gap and supplies no interacting trajectory.

The adjacent exact verifier checks complete polynomial identities,
both full endpoint spin-color hopping blocks, the actual lattice staple
constructions, and all displayed rational constants. Its finite cases
do not evaluate the complete `N=36` integral or prove the analytic
large-cutoff conclusion. Additional construction credit is zero.

The retained supplier [1] already proves the full quartic minor degree
and a conditional density bound at an arbitrary link value. It does not
contain the action-excess tail centered at an actual staple minimum,
its norm-valued form, or the all-link union conclusion above. The retained
supplier [5] already proves reality and positive-mass Pfaffian positivity;
equation (16) adds the full rank-eight single-link comparison. These are
the novelty boundaries relative to the captured suppliers, not a claim
of an exhaustive literature or repository novelty search.

[1]: sources/eleven_link_absolute_minor_moments.md
[2]: sources/conditional_density_and_full_sources.md
[3]: sources/fine_gap.md
[4]: https://arxiv.org/abs/hep-lat/9808010
[5]: sources/positive_mass_contact.md
