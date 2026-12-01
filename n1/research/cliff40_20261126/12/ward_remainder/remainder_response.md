# An explicit Ward-response bound for the complete first-step remainder

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, odd_calendar agent.
Issue 146 / Cliff40-12; Wilson–Majorana; frozen gate C15.
Parent PR167: `9ce8a0d8426c15488b61b60059a7ffa06b4021a0`.
Original main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Prior coefficient science: `3c92ebe98b97760e2f42b88dafa5c57f697938cb`.

**Proved here.** The accepted complete first Wilson-block norm supplies
an explicit bound on the prescribed supersymmetry variation of its
**entire C13 remainder**. The retained radius stays two; every original
source radius stays fixed. The costs are a smaller coarse analytic
radius and an explicitly paid connected-support exponent. Complete
first and second momentum-jet bounds then supply the remainder term in
[the prior coefficient theorem, (21)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c92ebe98b97760e2f42b88dafa5c57f697938cb/n1/research/cliff40_20261126/12/ward_coercivity/full_ward_coefficient_conditioning.md).
No additional marked-activity price is assumed for this result.

This is an actual **finite, volume-uniform first-step supplier**. It is
not a small Ward-defect estimate. The displayed complete reference
budget contains its original inverse-square gauge-coupling cost. The
induced-versus-prescribed Ward comparison, physical normalization,
current/thermal comparison, and later-depth input admission remain
separate. Section 8 states precisely what the new bound does and does
not accomplish.

## 1. Pinned input and the unchanged complete norm

The immutable source paths, Git blobs, SHA-256 hashes, and exact uses are
in [source_registry.json](source_registry.json). The required inputs are:

1. [The full Wilson variation, (15)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
2. [The accepted complete finite-cutoff C13 extraction, (12), (14), and (18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md).
3. [The actual complete coarse-analytic first-step theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/compact/complete_coarse_analytic_first_step.md),
   [its finite-collar coefficient theorem, Section 7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/quartic/finite_collar_gaussian_coefficients.md),
   and the **local-staircase** complete reference budget
   [equation (23)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/complete_reference_budget.md).

Use exactly the canonical coefficient norm specified in
[full_covariant_extraction.md, Section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage40_connected_20261124/extraction/full_covariant_extraction.md):
sum absolute Taylor/Grassmann coefficients, with their analytic,
retained-fermion, and original-source radius weights, **before** taking
the rooted support supremum. The scalar coefficient is included. Only
that norm definition is used from the older conditional extraction;
its atomwise gauge-covariance hypothesis is not imported.

Supports are the complete connected graphs on coarse sites. They include
both endpoints of every read coarse link and the locations of every
retained field and original source. The accepted full-word/collar
representation supplies these supports. A convention recording only the
starting endpoint of a read link is not covered by the constants below.
Original fine source coordinates retain their individual labels and
radii inside their coarse cells. The factor 81 converting a fine root
to a coarse root has already been paid in the accepted complete input
budget; it is not paid again here.

Write the extraction exponent as `a_ext`, the notation of the complete
reference budget. Thus `a` in the accepted C13 remainder formulas is
`a_ext` here. Its earlier scalar-input exponent inside that reference
budget retains its original, separate meaning.

The argument applies to any supplied complete analytic interaction,
including its scalar part. Its application below is the exact C13
remainder of the **actual** first blocked logarithm, not a formal
unidentified interaction. No particular Grassmann degree or source
family is removed. The norms of all odd output coefficients use the
same absolute coefficient convention as the even input.

## 2. Full variation and the complete open spinor parameter

Use the prescribed version of the original odd variation on the
canonical retained field `chi` and actual coarse links. With
`T_a=-i sigma_a/2`, it is

\[
\begin{split}
 Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
 g v^a_{x\mu}
 &=\frac{g^2}{2}\left[
 \chi_x^{aT}C\gamma_\mu\xi_x
 +(\operatorname{Ad}U_{x\mu})^{ab}
          \chi_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}\right],\\
 gQ_\xi\chi_x^a&=-\gamma(F_x^a)\xi_x,
 \qquad
 \gamma(F^a)=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}^a .
\end{split}
\tag{1}
\]

Every four-spinor and all three adjoint colors occur in (1). The
commuting parameter `xi` has its original antiperiodic temporal
continuation; its adjacent endpoint product with `chi` is periodic.
No globally constant nonzero thermal spinor is used.

For the estimate, retain every coefficient of `xi_x` as an open
commuting test-parameter coefficient, with coefficient weight one.
The output is linear in this parameter. This bookkeeping is a sum
over its full four positions at every site where it occurs, not a
bound for one selected test spinor. All original physical source
weights are unchanged. Their variables are spectators for the
**prescribed** derivation (1), while all gauge dependence of their
coefficient functions is differentiated. Additional contacts of an
actual induced blocking operation remain its separate comparison
term; they are not asserted to equal (1).

The chosen coarse center is the identity configuration. We estimate
the actual complete blocked functional in its already proved analytic
chart about that center. The underlying first-step integration still
ranges over the entire compact fine field space. The result is not
claimed as a supremum over arbitrary real coarse chart centers.

## 3. Exact Cayley chart and gauge derivative

Use the Cayley coordinates already admitted in the accepted C13 proof:

\[
 U_e(w)=\frac{(1-w_e\cdot w_e)I+2i\,w_e\cdot\sigma}
                      {1+w_e\cdot w_e},
 \qquad r_C=\frac{\min\{\rho,1\}}{24}.
\tag{2}
\]

For the source's Pauli exponential coordinate `u`,
`U=exp(i u dot sigma/2)`. The complete coefficient substitution has

\[
 \|u(w)\|_{\text{sum of three coordinates},r_C}
 \le\frac{12r_C}{1-9r_C^2}
 \le\frac{32\min\{\rho,1\}}{63}<\rho .
\tag{3}
\]

This is the source's actual coefficient-domain inclusion, not an
inference from a real supremum. Substitution therefore does not
increase the complete input coefficient norm. It is local on each
read link and does not enlarge its support.

Differentiate (2) by the original left multiplication
`U -> exp(t T_a)U`. Exact matrix multiplication gives

\[
 X_a w_b=-\frac14\left[
       (1-w\cdot w)\delta_{ab}+2w_aw_b
                    +2\sum_c\epsilon_{abc}w_c\right].
\tag{4}
\]

Here `a,b,c` label the complete three-color Lie algebra, as in the
source. Equation (4) is checked by substituting it into
`sum_b (X_a w_b) partial_(w_b) U=T_a U`; it retains the exact
normalization and order of the original link derivative.

At any coefficient radius `0<t<=1/48`, the complete matrix majorant is

\[
 \|U\|_t,\ \|U^{-1}\|_t
 \le\frac{1+6t+3t^2}{1-3t^2}
 \le\frac{865}{767}<\frac87.
\tag{5}
\]

The matrix norm in each Taylor coefficient is the fundamental operator
norm, and the coefficient sum is outside it. Since
`Ad(U)^(ab)=-2 tr_2(T_a U T_b U^(-1))`, every adjoint entry has
coefficient norm at most the square of (5). Thus

\[
 \sum_b\|\operatorname{Ad}(U)^{ab}\|_t
 <3(8/7)^2=\frac{192}{49}<4.
\tag{6}
\]

No Hilbert-row bound is transferred to this canonical coefficient
norm. In the literal source basis `C gamma_mu` is a monomial unitary
matrix, with four nonzero entries. The complete bilinear
`chi^T C gamma_mu xi` consequently costs `4h` at retained radius `h`
and open-parameter coefficient weight one. Equations (1) and (6) give

\[
 \|g v^a_{x\mu}\|\le10g^2h.
\tag{7}
\]

For a fixed output Cayley coordinate, the sum of the three coefficients
in (4) has the explicit bound

\[
 \sum_a\|X_a w_b\|_t
 \le\frac14+t+\frac74t^2
 \le\frac{2503}{9216}<\frac13.
\tag{8}
\]

Combining before applying the coefficient norm gives

\[
                 \|gQ_\xi w_b\|\le4g^2h .
\tag{9}
\]

Both endpoint fermions and parameters are on the original link support.
This part of the variation adds no support vertex.

For an arbitrary analytic atom, summing all its coordinate derivatives
at radius `r_C/2` costs at most `2/r_C` times its radius-`r_C` norm.
Indeed a Taylor monomial of total degree `n` contributes the factor
`n(r_C/2)^(n-1)` after this sum. For all `n>=1`,

\[
 n(r_C/2)^{n-1}\le\frac{2}{r_C}r_C^n.
\tag{10}
\]

The sum is over the actual coordinate occurrences, not the number
of links in the total volume. Equation (10) holds with every retained
and original-source coefficient present. At `h=2`, (9)–(10) give
the complete gauge-variation price `16g^2/r_C`.

## 4. Complete fermion shift and the support payment

At the identity coarse center the constant term of each plaquette
word and its inverse is the identity. Their difference therefore has
zero constant term. For one clover leaf, its full color coefficient,
including the factor `1/8`, has coefficient bound

\[
\frac12\left[
\left(\frac{1+6t+3t^2}{1-3t^2}\right)^4-1\right].
\tag{11}
\]

The factor one half follows from the four-link word, the two
orientations, and `F^a=-2 tr_2(T_a F)`. It does not select a color.
There are four leaves in each of the six planes. Every
`gamma_mu gamma_nu` is again a monomial unitary matrix. For any
retained spinor/color coordinate, summing its entire open-parameter
coefficient list therefore gives

\[
 \|gQ_\xi\chi_x^a\|_{\text{each full coordinate}}
 \le12\left[
\left(\frac{1+6t+3t^2}{1-3t^2}\right)^4-1\right]
 \le504t .
\tag{12}
\]

To verify the last constant without numerical estimates, subtract one
from (5). On the stated interval,

\[
\frac{6t+6t^2}{1-3t^2}\le7t,
\qquad
4\cdot7\left(\frac87\right)^3
=\frac{2048}{49}<42.
\tag{13}
\]

Factoring a fourth power minus one proves (12). At the output radius
`t=r_C/2` its bound is `252r_C`.

An atom with complete support `Y` contains at most `12|Y|` retained
Majorana coordinates. Its canonical Grassmann derivative sum at the
**same** retained radius two is bounded by

\[
 \sum_{\text{retained coordinates}}
       \|\partial_\chi(\text{atom})\|_{2}
 \le6|Y|\,\|\text{atom}\|_{2}.
\tag{14}
\]

For a monomial of retained degree `n`, the exact derivative price is
`n/2`; `n<=12|Y|` proves (14). Original-source degrees do not enter
this count because (1) does not differentiate their tags. Their entire
radius weights remain on both sides.

Keep each individual clover leaf as its own attached term. Its
four-vertex support contains the differentiated fermion's site, so
it adds at most three vertices to `Y`. Replacing `Y` by its entire
neighborhood would give a different and unnecessary support price.
For one new root, the differentiated site can differ from that root
by zero, one signed coordinate vector, or two signed vectors in distinct
directions. The complete count is

\[
                          1+8+24=33.
\tag{15}
\]

Periodic identifications can only reduce this count. Let
`0<delta<a_ext`. The output support weight is at most

\[
 e^{(a_{\rm ext}-\delta)|Y\cup\text{leaf}|}
 \le e^{3(a_{\rm ext}-\delta)}
        e^{a_{\rm ext}|Y|}e^{-\delta|Y|}.
\tag{16}
\]

The elementary exponential-series inequality pays the remaining size:

\[
                |Y|e^{-\delta|Y|}\le\frac1\delta.
\tag{17}
\]

For precision, root each attached term either in its old `Y` or in
one of its leaf vertices. Sum over the at most 33 possible old
anchor offsets. At each such anchor, the complete derivative sum
over all coordinates in the same `Y` is already paid by (14).
Then (16)–(17) and the original rooted supremum apply. There is no
second uncharged sum over the volume or over sites of `Y`.

The resulting complete fermion-variation price is

\[
 252\cdot6\cdot33\,
 \frac{e^{3(a_{\rm ext}-\delta)}r_C}{\delta}
 =\frac{49896e^{3(a_{\rm ext}-\delta)}r_C}{\delta}.
\tag{18}
\]

## 5. Complete analytic Ward bound

Apply the odd product rule to each full atom, retaining every sign and
all original sources, and use the absolute coefficient estimates only
after the actual variation. Equations (9)–(18) prove

\[
\boxed{\begin{split}
&\|gQ_\xi(\text{entire remainder})\|
 _{a_{\rm ext}-\delta,\,2,\,r_C/2,\,\text{all original sources and }\xi}\\
&\quad\le
 \left[\frac{16g^2}{r_C}
       +\frac{49896e^{3(a_{\rm ext}-\delta)}r_C}{\delta}\right]
 \|\text{entire remainder}\|
 _{a_{\rm ext},\,2,\,\rho,\,\text{all original sources}}.
\end{split}}
\tag{19}
\]

The input radius `rho` is in the source exponential coordinates;
the output radius is in (2). Equation (3) supplies the exact conversion.
The estimate is uniform in the number of coarse sites and all physical
source degrees admitted by the input norm. In particular it does not
use a positive conditional Majorana measure or a background Dirac inverse.

The physical first-step theorem already differentiates the assembled
analytic output of its entire compact integral. We apply (19) to that
output. We neither differentiate a hard eligibility indicator as zero
nor replace the complete scalar normalization by a frozen value.
Fixed-base atoms need not be individually gauge covariant: the
derivative is the derivative of their actual convergent analytic sum.

For the convenient choice `delta=a_ext/2`, (19) becomes

\[
\boxed{\begin{split}
&\|gQ_\xi(\text{entire remainder})\|
 _{a_{\rm ext}/2,\,2,\,r_C/2,\,\text{all original sources and }\xi}\\
&\quad\le
 \left[\frac{16g^2}{r_C}
       +\frac{99792e^{3a_{\rm ext}/2}r_C}{a_{\rm ext}}\right]
 \|\text{entire remainder}\|
 _{a_{\rm ext},\,2,\,\rho,\,\text{all original sources}}.
\end{split}}
\tag{20}
\]

## 6. The actual complete first-step specialization

On the independent-volume family, where every coarse period is at least
nine, the accepted C13 theorem supplies

\[
\boxed{\begin{split}
&\|\text{entire remainder}\|
 _{a_{\rm ext},\,2,\,\rho,\,\text{all original sources}}\\
&\le\epsilon_{\rm full,E}(g)
 \left[2+72e^{a_{\rm ext}}
       +\frac{4320}{a_{\rm ext}}e^{3\rho+2a_{\rm ext}}
       +101250e^{12\rho+17a_{\rm ext}}
                      \left(\frac{462}{\rho^2}+\frac{30}{\rho^4}\right)
 \right].
\end{split}}
\tag{21}
\]

This is its equation (12), applied to the whole physical output with the
**correct** reference split. The exact complete input from source (23) is

\[
\begin{split}
\epsilon_{\rm full,E}(g)
={}&e^{4a_{\rm ext}}|k(g)|\\
&+81\left[\epsilon_{\rm guarded}(g)
 +\frac{C_{\rm comp}\,472716e^{26244a}}{g^2}
 +\frac12L_E+\frac12C_{\rm comp}L_f+C_\chi\right].
\end{split}
\tag{22}
\]

Every symbol on the right is the specified constant of that source.
The `a` in the stationary-action bound is its original scalar-input
exponent, not a newly identified extraction exponent. There is one
local-staircase Gaussian determinant. The Haar density and guarded
Jacobian are already in `epsilon_guarded`; the alternative stationary
terms `C_J` and `L_g/2` must not be added.

On the actual nonempty domain selected in the complete first-step
theorem, the finite-collar activity-ball estimate also gives

\[
                    \epsilon_{\rm guarded}(g)\le\sigma/2.
\tag{23}
\]

This follows from the factor-two activity reserve in its equations
(3), (12)–(16) and the finite-collar theorem, Section 7, (34)–(35).
Use the common positive support domain, including
`4 a_ext<=sigma/2` and the other reference restrictions, exactly as
in the accepted source. Thus (22) may be replaced by its fully
explicit right side with `sigma/2` in place of `epsilon_guarded(g)`.
It is not an assumed bound on an unknown later interacting density.

Combining (20)–(23) gives an unconditional consequence of the accepted
actual first-step theorem for every parameter in that theorem's
specified domain. All original compact fine configurations have already
been integrated in that input. Every complete scalar, quadratic,
higher-fermion, original-source and winding term remains in its remainder.

For a smaller compatible torus, use the exact dependent-basis extraction
and its equation (18). The multiplier of `epsilon_full,E(g)` in (21)
is then replaced by

\[
 2+C_{\rm small}(\rho)
    \max\{24e^{a_{\rm ext}},\,
           216e^{3\rho+2a_{\rm ext}},\,
           1250e^{12\rho+17a_{\rm ext}}\}.
\tag{24}
\]

Here `C_small(rho)` is the **explicit** constant in that source's (17).
Its large finite price is retained. The differentiation estimate (19)
is unchanged. No sixty-eight-column finite-torus independence is inferred
on a smaller torus from this norm statement.

The sharper `81 epsilon_guarded(g)` bound for retained degrees at least
three does not replace (22) in a bound for the **complete** remainder.
The scalar and quadratic reference contributions must still be present.

## 7. Full local momentum readouts

The output norm in (20) contains the entire open `xi` coefficient list.
To read a source-free `A chi` coefficient, keep its full spinor and color
matrices and read the corresponding original-source coefficient. This
does not alter the full source functional or its other coefficients.

For the original anti-Hermitian connection coefficient,
`U=exp(A^a T_a)`, (2) gives the exact linear relation

\[
                         w=-A/4+\text{higher gauge degree}.
\tag{25}
\]

Consequently one physical `A` coefficient costs `1/(4s)` when the
Cayley coefficient radius is `s`; one retained `chi` coefficient at
radius two costs `1/2`. Their total cost is `1/(8s)`. Factoring
`xi^T C` does not increase the coefficient sum, because the literal
charge matrix is monomial unitary. All open spinor positions were
already counted; no fixed-spinor norm is being promoted to a matrix norm.

Anchor the single read `A` link at its starting coarse site. Every
contributing support contains that site and both ends of the link.
The full sum over all four link directions and all spin/color entries
is already part of the original coefficient norm at that root.
This is a per-site local readout, not a sum over all translates followed
by an unproved cancellation of volume.

Use the source's shortest thermal lifts, including all ties with their
weights and signs. For a lifted `A` link use its midpoint; the retained
fermion displacement from that midpoint has one-norm at most `|Y|`.
A connected path in the full declared graph supplies the bound;
the shortest convention can only improve it. Nonwinding cover supports
use their consistent lifts. Winding coefficients are still present in
the finite-torus readout and its stated comparison.

Reading the constant-parameter local jet means summing the corresponding
open `xi` coefficients before any physical test is chosen. The triangle
inequality is a contraction of their complete coefficient sum. It
does not choose a globally constant thermal spinor. All parameter-gradient
and seam coefficients remain in the full norm and in the current/cover
comparison with the physical Ward functional.

For momentum degree `j`, the sum over **all** momentum monomials is

\[
 \sum_{|\alpha|=j}\frac{|\text{displacement}^{\alpha}|}{\alpha!}
 =\frac{|\text{displacement}|_1^j}{j!}
 \le\frac{|Y|^j}{j!},
 \qquad
 |Y|^je^{-b|Y|}\le j!b^{-j}.
\tag{26}
\]

There is no omitted mixed-momentum factor of two. These are the full
polynomial coefficients, with each monomial counted once, as in the
prior 640-by-61 map. With support exponent `b` and Cayley radius `s`,
the entire degree-`j` readout therefore has coefficient-sum bound
`1/(8s b^j)` times the complete Ward norm.

The full invariant two-adjoint tensor is retained. Its common spinor
coefficient Frobenius norm, equivalently the full color squared norm
divided by three before taking the square root, is bounded by the
entire physical coefficient sum just obtained. This is conservative;
no color is selected and no missing color factor is needed.

Set `s=r_C/2`, `b=a_ext/2`. The six curvature coefficient readouts
needed for the mass response are part of the entire first momentum
jet. A general remainder is not assumed to lie in the six-mass image
or to have no other first-jet coefficients. Retaining those other
coefficients as well only strengthens the following bound. The two
readout estimates are

\[
\boxed{\begin{split}
\|\text{six complete mass-response readouts of }gQ_\xi
                             (\text{remainder})\|
&\le\frac1{2r_Ca_{\rm ext}}
 \|gQ_\xi(\text{entire remainder})\|
 _{a_{\rm ext}/2,\,2,\,r_C/2,\,\text{all sources and }\xi},\\
\|\text{complete dimension-four response readout of }gQ_\xi
                             (\text{remainder})\|
&\le\frac1{r_Ca_{\rm ext}^2}
 \|gQ_\xi(\text{entire remainder})\|
 _{a_{\rm ext}/2,\,2,\,r_C/2,\,\text{all sources and }\xi}.
\end{split}}
\tag{27}
\]

The second line retains all four gauge-polarization labels, all ten
quadratic momentum monomials, and every four-by-four spinor matrix.
The first line bounds the full six plane matrices by the larger complete
first-jet list. It does not silently identify an arbitrary remainder
with a mass representative.

Combining (20), (21), and (27) supplies explicit values for the complete
remainder-response term of the prior coefficient theorem's (21).
Its original `g Q` normalization is unchanged. To convert back to a
physical `Q` estimate, divide the displayed bound by the same positive
`g`. To convert coefficient estimates to local activity budgets, use
that theorem's (23)–(24), including its original `g^(-2)` gauge prices.
The support reserve in (26) has been spent on the readout; the later
finite-representative activity costs are separately displayed constants.

The actual cover theorem used for bulk identification is explicitly
a first-step theorem. Finite-versus-bulk and current/thermal comparisons
remain as in the prior result. An analytic zero-momentum coordinate
is not asserted to be an allowed physical thermal mode.

## 8. Finiteness, smallness, and the remaining joint estimate

This result supplies an actual remainder invoice from the accepted
first-step norm. It requires no separately assumed `gamma_xi` activity
price, no independent conditional inverse, and no norm comparison
between C10 and the stronger C13 coefficient norm.

It does not establish smallness. At the fixed positive radii and
support parameters selected before `g`, the complete reference budget
satisfies

\[
 \epsilon_{\rm full,E}(g)
 \ge\frac{81C_{\rm comp}\,472716e^{26244a}}{g^2}.
\tag{28}
\]

Thus the **displayed upper-bound expression** obtained by multiplying
(20) and (21) contains a positive multiple of `g^(-2)`. That numerical
majorant does not tend to zero as `g` tends to zero in the admitted
domain. Equation (28) is a lower bound on this supplied majorant, not
a lower bound on the actual Ward response. Further cancellations may
improve the actual response, but they are not proved by absolute
analytic differentiation.

The complete finite-probe remainder can have nonzero low engineering
response: the prior full covariant degree-six example proves this.
Neither its coefficient labels nor a formal engineering assignment
make the remainder term vanish. The present bound pays it instead.

The remaining joint problem is to combine this concrete supplier with
the complete transported Ward density and the induced-versus-prescribed
comparison, including the same normalized law, every source contact,
and the required current/thermal/cover estimates. To prove a useful
strict renormalization contraction one must additionally improve the
resulting forcing and control the entire irrelevant interaction. The
present proof does not infer either improvement from finiteness.

No later-depth theorem, physical mass root, milestone completion,
criterion change, or score increase is claimed. The actual matrix and
support calculations are finite exact checks; the volume-uniform
analytic inequality is the proof above. No Lean declaration or build
is supplied.

## 9. Exact verification and comparison with concurrent packets

[verify_remainder_response.py](verify_remainder_response.py) checks the
full rational SU(2) Cayley identities, coefficient normalization,
Clifford/source counts, all clover root offsets, exact derivative
prices and complete first/second-momentum readout factors. Its finite
controls include all twelve retained generators and spectator source
coefficients, an actual small SU(2) adjoint row whose coefficient norm
exceeds its Hilbert-row norm, and the failure of radius/support-free
derivative estimates. The verifier also checks every pinned proof-input
file byte and replays the certificate exactly.

The registry records three immutable comparison heads. PR164's kernel
derivative bounds and PR165's complete Ward transport are separate
operator/functional statements. PR166's marked connected theorem
assumes its complete marked prices. None supplies the actual complete
C13 remainder bound (19)–(23). Their estimates are not used as proof
premises here. The distinct reviewer is identified in the enclosing
PR167 continuation; AI review is not external human refereeing or
formal verification.
