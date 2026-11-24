# Complete Majorana forests before compact gauge integration

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: Issue 27.**

This is an interacting-input interface. The fermionic forest components
remain activities carrying their original compact bad-core charges.
Every added covariance and source support is retained, and new gauge
overlaps are grouped before the bosonic forest. No fermionic logarithm
is inserted while its rare-region weight is still absent.

The complete all-depth compact reference envelope and the final compact
assembly remain separate inputs requiring review. This note does not
claim later physical input-class membership or a running trajectory.

## 1. An explicit unintegrated interaction class

Use the full reference in
[global_stabilized_majorana_reference.md](../extraction/global_stabilized_majorana_reference.md).
Write the exact remaining interaction as a sum of connected-support
atoms, retaining its scalar term, every fine Majorana degree and every
source mark. The curvature quadratic used to change the reference stays
in this interaction with the exact opposite sign.

Fix a positive fine fermion radius \(h\), positive source radii and a
support parameter \(a>0\). Use the complete canonical exterior coefficient
norm, supremized over forest variables and fixed root gauge frames.
Require two bounds on the same unintegrated atoms:

1. Their GOOD joint analytic rooted norm at support exponent \(1024a\)
   is at most \(\epsilon_V\).
2. Every canonical coefficient has an envelope on every compact field
   and on the allowed contour neighborhood. The sum of these individual
   coefficient envelopes has rooted norm at exponent \(1024a\) at most
   \(B_V<\infty\).

The second bound sums separate compact suprema before support summation;
it is not inferred from the chart bound. These are conditions on actual
local functions before integration, not on the desired conclusion.
The physical initial interaction is exactly zero. Nonzero finite local
gauge-invariant polynomials with all even Majorana degrees also belong
to this class when their GOOD coefficients are sufficiently small.
The exact curvature reference correction has the finite global and small
chart bounds of equations (14), (19) of the cited reference note, after
the stated support composition. No generated term is removed.

Assign every interaction atom whose full support meets a bad core \(D\)
to that core's insertion. With fine-site cardinality,
\[
 \sum_{Y:Y\cap D\ne\varnothing}\|V_Y\|_{\mathrm{global},h}
       \le B_V|D|,\qquad
 \left\|\exp\sum_{Y:Y\cap D\ne\varnothing}V_Y\right\|_{\mathrm{global},h}
       \le e^{B_V|D|}.                                      \tag{1}
\]
For coarse-cell cardinality replace \(|D|\) on the right by \(81|D|\).
Keep the exponential's complete support list. GOOD factors are their
exact exponential minus one with the original exclusion tags. The
global constant may be large: its cost in (1) is paid by the compact
rare-core charge.

## 2. Full Majorana covariance and source shift

Put \(L_j^+=D_j^++m+Q^\dagger Q\), \(G=(L_j^+)^{-1}\). The covariance
of the normalized full fine Majorana Gaussian is \(GC^{-1}\), with
the original charge matrix \(C\). Gaussian completion retains exactly
\[
 3^{-6V_c}\frac{\operatorname{Pf}(CL_j^+)}{\operatorname{Pf}C}
 \exp\left[-\frac12\chi^TCD'\chi+
 \sqrt3\,\eta^TFGQ^\dagger\chi
 -\frac12\eta^TFGC^{-1}F^T\eta\right]                         \tag{2}
\]
and makes the full substitution inside the interaction
\[
 \lambda=\xi+\sqrt3GQ^\dagger\chi-GC^{-1}F^T\eta,
 \qquad \mathbb E(\xi\xi^T)=GC^{-1}.                        \tag{3}
\]
The source is left placed. The scalar fine Pfaffian remains part of
the actual gauge weight. All gauge-dependent source terms remain inside
gauge and forest Haar integration. No physical retained Pfaffian is
inverted.

Assume the complete covariance has actual connected coefficient atoms
with row/column budget \(\Lambda\ge1\), and a finite rooted budget,
at support exponent at least \(128a\). These are sums of coefficientwise
compact suprema, including the full constant coefficient. Let
\(h_{\mathrm{ext}}\) bound the complete row norm of the shift in (3).
Require
\[
                     h\ge\sqrt{2\Lambda}+h_{\mathrm{ext}}. \tag{4}
\]
The analytic Majorana Gram lemma gives each residual Wick coefficient
of degree \(k\) the full attachment bound \((2\Lambda)^{k/2}\), uniformly
under positive replica interpolation. With the shift, the bound becomes
\((\sqrt{2\Lambda}+h_{\mathrm{ext}})^k\). This coefficient estimate
uses the multilinear skew Gram vectors before summation; individual Wick
pairings are not bounded separately.

## 3. Activities carrying their original rare charges

First perform the exact original overlap grouping of scalar, interaction,
cutoff and bad-core primitive factors. An activity is even in the combined
fine and external Grassmann algebra. Its fine Majorana degree need not be
even: every odd fine-degree term with an odd external-source coefficient
remains. The full signed forest identity is applied over this graded
coefficient algebra, and the bounds below apply to every fine degree.
Its declared
support contains all original variables. Compatibility implies disjoint
actual fine Majorana and Gaussian/Haar variables; original tag exclusions
remain.

For each canonical coefficient require the compact theorem's actual
positive quadratic envelope, with matrix \(V_i\ge0\), its original
compact core and its original hard-test labels. Let \(b_i\) be the sum
of the individual coefficient prefactors at fine fermion radius \(h\).
Let \(w_i\) be its prefactor times the eventual compact-core, positive-cut
rank and simultaneous hard-test charges.

Such a charge is not a pointwise upper bound for a rare indicator.
Its relevant property is multiplicativity for compatible products:
their original positive matrices add, their test labels unite without
duplication, and their ultimate gauge-integration charge is at most the
product of the individual charges. The compact bad variables are not
integrated before their newly attached supports are known.
The factor in (1) multiplies this original core charge. Grouping never
replaces a cut matrix by a matrix on a longer source support.

Suppose the resulting initial charge norm is
\[
             \epsilon=\sup_x\sum_{i:x\in Y_i}
                             w_i e^{64a|Y_i|}.             \tag{5}
\]
The large bad polynomial is small here because its original compact
rarity is retained, not because its unweighted coefficient is small.

## 4. Exact fermionic forest and its all-degree bound

For each selected compatible family, apply the forest identity directly
to its full Gaussian expectation. Equivalently, use the moment-partition
identity and represent each connected Gaussian cumulant by its positive
tree interpolation. The primary identity is Theorem 3 of
Salmhofer--Wieczerkowski,
[*Positivity and convergence in fermionic quantum field theory*](https://arxiv.org/pdf/math-ph/9909002).
Only the tree identity is imported; the full Majorana and scalar
coefficient bounds are supplied by the separate analytic Gram lemma.

A vertex of incidence \(d\) receives \(d\) Grassmann derivatives.
A given fine coordinate can be differentiated at most once. For an
original degree \(k\le12|Y|\), equation (4) gives
\[
 (k)_d(\sqrt{2\Lambda}+h_{\mathrm{ext}})^{k-d}
 \le h^k(12|Y|/h)^d,\qquad
 (12|Y|/h)^d e^{-32a|Y|}
       \le d!\left(\frac3{8ah}\right)^d.                    \tag{6}
\]
Each tree edge keeps its actual covariance coefficient and its complete
background support. Every residual field and source contraction stays
inside the coefficient Gram bound. Thus the original rare charges
multiply throughout the tree estimate.

For \(p\ge2\) the complete incidence sum is
\[
 \sum_{T\text{ on }p\text{ labelled vertices}}\prod_i d_i!
 =(p-2)!\binom{3p-3}{p-2}\le(p-2)!8^{p-1}.                \tag{7}
\]
The family symmetry factor and the choice of a root vertex cancel the
remaining vertex factorial. Define
\[
 S_a=\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4,\qquad
 B_f=\frac{18\Lambda}{(8a)^2h^2},\qquad
 A_f=2^{24}(1+a^{-1})^3e^{32a}S_a^4.                       \tag{8}
\]
The factor two in \(B_f\) allows both derivative orderings. Leaf sums
use the covariance row budget. The conservative \(A_f\) covers roots
on original supports, tree coefficients, residual Gram coefficients
and external-shift coefficients. The earlier complete integration
proof in
[non_gaussian_majorana_interface.md, sections 3--4](../../stage35_followup_20261124/gauge/non_gaussian_majorana_interface.md),
with its base tree parameter \(8a\), and
[analytic_majorana_gram.md, section 3](../../stage35_followup_20261124/gauge/analytic_majorana_gram.md)
supplies the factors
\(32e^{16a}S_a\), \(1024(1+a^{-1})e^{4a}S_a\), and
\((32/a)e^{2a}S_a\); their product is smaller than \(A_f\).
Explicitly, that product is
\(2^{20}a^{-1}(1+a^{-1})e^{22a}S_a^3\).
Each added piece has a preexisting endpoint; a spare exponent \(a\)
pays its endpoint-to-root sum. At most \(12|Y|\) residual or shifted
legs are possible, paid by \(12|Y|e^{-a|Y|}\le12/a\).
Including this last factor, the ratio of \(A_f\) to the displayed
product is at least
\((4/3)(1+a)^2e^{10a}S_a>1\).
The \(64a\) input and \(128a\) covariance weights retain these margins
after (6).

The resulting fermionic forest components have rooted charge norm
at exponent \(8a\) bounded by
\[
        F(\epsilon)=\frac{A_f\epsilon}{1-8B_f\epsilon},
                       \qquad8B_f\epsilon<1.              \tag{9}
\]
They remain activities with their original positive matrices, compact
cores, hard tests, sources and full covariance supports. Equation (9)
is not a fermionic logarithm inserted into the gauge action.

## 5. Regroup the new gauge supports before bosonic integration

Different fermionic forest components can acquire common gauge or
forest Haar variables through covariance and shift atoms. Group
connected components of their full declared-support overlap graph.
Keep all original tag constraints and label data. Every original
conflict has an original common anchor, hence becomes internal to a
joined component. Unpacking recovers the original compatible family,
fermionic forest and all coefficient-support choices. The overlap
partition is unique, proving the exact regrouping identity.

All compact bad variables touched by a covariance atom now lie in the
same joined component as their original core insertion. Integrate them
there with the original positive onsite/cut bounds. Independent forest
Haar variables are integrated there as well, before any final logarithm.

For an explicit conservative estimate, if the component norm is \(u\)
at exponent \(8a\), the joined norm at exponent \(2a\) is at most
\[
                       G(u)=\frac{u}{1-2u/a},\qquad2u/a<1. \tag{10}
\]
Dominate an overlap-connected set by its rooted spanning trees.
A vertex with \(k\) children costs at most \(|Y|^k\) choices of overlap
anchors. Spend \(2a|Y|\) and use
\(|Y|^ke^{-2a|Y|}\le k!/(2a)^k\).
Rooted labelled trees weighted by their child factorials have sum
\((p-1)!\,\mathrm{Catalan}_{p-1}\le(p-1)!4^{p-1}\).
The symmetry factor gives the geometric series (10). Ignoring
inadmissible label combinations only enlarges its nonnegative bound.

Thus the final joined charge norm is at most \(G(F(\epsilon))\).
It is a valid input for the compact gauge Gaussian theorem, including
its finite-collar complete coarse-coefficient extension. The rank
charge still belongs only to the original positive cut matrices.

## 6. Quantitative survival of a compact bad-core mark

Distinguish an actual compact bad-core mark from the auxiliary Gaussian
cutoff tests, which already occur in the GOOD integral. Let
\(\epsilon_{\mathrm{bad}}\) bound the original activities with at least
one actual compact bad core; let \(\epsilon\) bound all activities.
The nonnegative homogeneous majorants above can be marked at one of
their original vertices. Their derivatives give
\[
 \epsilon_{\mathrm{bad}}^{\mathrm{joined}}
 \le\frac{A_f\epsilon_{\mathrm{bad}}}
 {(1-8B_f\epsilon)^2[1-2F(\epsilon)/a]^2}.                 \tag{11}
\]
This counts a marked vertex; it divides by neither a probability nor
an unmarked activity.

Once the final gauge Gaussian/Mayer conditions hold with a factor-two
activity reserve, the resulting complete coefficient logarithm is
locally Lipschitz in this charge norm. If its output bound on the
activity ball of radius \(2u_0\) is \(M_0\), Cauchy's formula gives
on the radius \(u_0\) ball
\[
 \|W_{\mathrm{full}}-W_{\mathrm{GOOD}}\|
       \le(M_0/u_0)\epsilon_{\mathrm{bad}}^{\mathrm{joined}}. \tag{12}
\]
Integrate its derivative along the segment turning on the bad-core
activities. A complex coefficient circle of charge radius \(u_0\)
around each point remains in the larger ball and uses the same
positive envelopes and cut matrices. The exact normalized ratio is
\(\exp(W_{\mathrm{full}}-W_{\mathrm{GOOD}})\), including its scalar
term and every source coefficient.

## 7. Precise scope for a scale theorem

This is a concrete non-Gaussian input class, specified before gauge
integration. Equations (1), (11) retain its finite global interaction
cost in the compact complement. All higher fermion degrees remain.
Uniform all-depth covariance and scalar reference envelopes, once
verified, make the displayed constants independent of step label.

A scale estimate must still use the actual sequence of admitted inputs,
their global constants, source radii, and physical norm rescalings.
An asserted sequence of small couplings alone is insufficient.
Neither (11) nor a formally summable rare sequence proves that a
physical output has the next global envelope or the larger fine
fermion radius required in (4). Those membership and trajectory
claims remain separate.
