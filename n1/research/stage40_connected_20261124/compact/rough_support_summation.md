# Complete rough-support summation before the Gaussian expectation

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is a scalar majorant theorem for the exact complete rough activities
in [exact_gaussian_rough_identity.md](exact_gaussian_rough_identity.md).
It supplies their rooted support sum, including arbitrarily many rough
components connected by the complete Majorana/source atoms. The
unbounded positive quadratic Gaussian cut ratios are recorded separately;
their uniform moment cost may be included in the displayed one-cell
weight. No already normalized gauge expectation is silently factored.

## 1. Inputs and coefficientwise envelopes

Use the same coarse-cell supports, positive action, exact on-site
normalization, bad components, and coefficientwise compact supremum
envelopes as the identity note. The global complete fine-density atoms
obey its equation (11) at exponent \(4a>0\). In coarse-cell images this
implies

\[
 \sup_x\sum_{Y\ni x}e^{4a|Y|}
            \|\mathcal F_Y\|_{\rm env}\le729B .
 \tag{1}
\]

There are 81 fine sites per coarse cell. This is the reason for the
factor \(81\) in (1); it is not omitted when converting a fine-rooted
bound to a cell-rooted one.

The exact scalar compact normalization gives the one-cell majorant

\[
 q_0(g)=
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
           \exp[-h g^{-1/4}/\pi^2],
 \qquad h\in\{1/3408,1/6816\}.
 \tag{2}
\]

The proof below may replace \(q_0(g)\) by any larger positive
one-cell bound that has already been justified. In particular,
the positive-cut Gaussian moment cost can be included using Section 6.

The coefficient envelopes are attached to actual source coefficients
before the compact integral. The sum of their absolute weighted
values is used in every estimate below. Consequently the majorant is
valid simultaneously for the full source polynomial, its complete
exponential, and every coefficient that they induce.

## 2. Counting the initial compact components

The graph joining cells at maximum-coordinate distance at most two
has degree at most

\[
 5^4-1=624.
 \tag{3}
\]

Every finite connected set of \(n\) cells containing a given cell has
a canonical rooted spanning tree. Its depth-first traversal is a
walk of \(2(n-1)\) steps, each with at most 624 choices, and the walk
determines its visited set. Therefore the number of such connected
sets is at most

\[
 624^{2(n-1)}=389376^{\,n-1}.
 \tag{4}
\]

The bound is unchanged on a finite periodic lattice; coincident
periodic neighbors only decrease the number of choices.

For a component \(D_i\), let \(J_i\) be its one-cell collar.
It has at most \(81|D_i|\) cells. It is connected in the ordinary
nearest-neighbor cell graph: one-cell cubes around successive
distance-two cells overlap, and each such cube is connected.

## 3. Complete lists anchored to a compact component

Expand the incident fine-density exponential into ordered lists
with the exact \(1/k!\) coefficients. Assign each selected atom to
the first bad component it meets, as in the identity note. For an
upper bound on the list assigned to a fixed component \(D_i\), one
may allow every atom meeting \(D_i\), without the first-component
restriction.

A list attached to \(D_i\) has enlarged support
\[
 J_i\cup Y_1\cup\cdots\cup Y_k .
 \tag{5}
\]
This support is connected, because every \(Y_j\) is connected and
meets \(D_i\). The scalar restoration factor remains inside the
compact integral and is bounded by one. Its support is already
contained in \(J_i\). The sum of the coefficientwise envelopes of
all ordered lists attached to this component, with full support
weight at exponent \(4a\), is at most

\[
\begin{split}
 &q_0(g)^{|D_i|}e^{4a|J_i|}
 \sum_{k=0}^\infty\frac1{k!}
   \left[
    \sum_{Y:Y\cap D_i\ne\varnothing}
           e^{4a|Y|}\|\mathcal F_Y\|_{\rm env}
   \right]^k\\
 &\qquad\le
 \left[q_0(g)e^{324a+729B}\right]^{|D_i|}.
\end{split}
\tag{6}
\]

Define the exact positive number on the right per cell by

\[
 q_1(g)=q_0(g)e^{324a+729B}.
 \tag{7}
\]

This use of ordered logarithm atoms avoids the unnecessary replacement
by \(\exp(\|\mathcal F_Y\|)-1\) separately for every atom.
The complete exponential is nevertheless retained.

For terminology in this proof only, call a bad component together
with its assigned complete list a decorated component. Its scalar
weight is the product of the envelopes in (6), with its exact
factorial. It is a bookkeeping majorant, not an assertion that its
compact integral factors from other components before their full
supports have been joined.

Choose the first cell of its bad component as its anchor. Equations
(4) and (6) imply, for any fixed anchor \(x\),

\[
 \sum_{\substack{\text{decorated components}\\\text{anchor }x}}
       e^{4a|\mathrm{support}|}
       (\text{scalar weight})
 \le \sum_{n\ge1}389376^{n-1}q_1(g)^n
 =\frac{q_1(g)}{1-389376q_1(g)}
 \tag{8}
\]

whenever \(389376q_1(g)<1\).

## 4. Rooting at any cell of the actual support

An enlarged support \(Z\) in (5) is connected and contains its
anchor \(x\). If it also contains a prescribed cell \(z\), then
\[
 |Z|\ge \operatorname{dist}(x,z)+1,
 \tag{9}
\]
where the distance is the ordinary nearest-neighbor cell distance.
Reserve two of the four input support exponents:
\[
 e^{2a|Z|}\le e^{4a|Z|}
                         e^{-2a\operatorname{dist}(x,z)}.
 \tag{10}
\]
The finite periodic sum is bounded by the infinite-cover sum
\[
 S_{2a}=\sum_{x\in\mathbb Z^4}e^{-2a|x|_1}
       =\left(\frac{1+e^{-2a}}{1-e^{-2a}}\right)^4.
 \tag{11}
\]
Combining (8)–(11) proves the complete rooted decorated-component
bound
\[
 \boxed{\displaystyle
 \sup_z\sum_{\substack{\text{decorated components}\\
                       \mathrm{support}\ni z}}
 e^{2a|\mathrm{support}|}(\text{scalar weight})
 \le \epsilon(g),\qquad
 \epsilon(g)=S_{2a}
       \frac{q_1(g)}{1-389376q_1(g)}.}
 \tag{12}
\]

This step is needed because the source support may extend far from
its compact bad core. Rooting only at a bad cell would not establish
the required support norm.

## 5. Joining all overlapping complete supports

In an exact term of the integral, join decorated components when
their enlarged supports intersect, and integrate their complete
compact variables jointly on each resulting union. The identity
note proves that different resulting unions then factor exactly.
The first-component assignment restriction, the required
disjointness of the original collars, and uniqueness of bad cells
can only decrease the sum of scalar absolute envelopes. They may
therefore be omitted in the following majorant.

Here is a self-contained overlap-tree estimate. Give each decorated
component with support \(Z\) its scalar weight multiplied by
\(e^{a|Z|}\). A finite connected family of these supports has at
least one spanning tree. Root a tree at a member containing a
prescribed cell \(z\). Its descendants at any vertex have supports
intersecting that vertex. Summing unordered descendants with their
factorials is bounded by the exponential of the sum of all possible
descendant weights.

More explicitly, start the nonnegative rooted-tree recursion with
zero and repeatedly replace the bound for a decorated component
of support \(Z\) and scalar weight \(w\) by
\[
 w e^{a|Z|}
       \exp\!\left(\sum_{Z'\cap Z\ne\varnothing}
                       \text{current rooted-tree weight at }Z'\right).
 \tag{13}
\]
If \(\epsilon(g)\le a\), induction using (12) bounds every iterate
by \(w e^{2a|Z|}\): indeed the sum in the exponent of (13) is at
most
\[
 \sum_{z'\in Z}\epsilon(g)\le a|Z|.
 \tag{14}
\]
Monotone convergence proves the same bound for the complete
rooted-tree sum.

For any connected family,
\[
 e^{a|\bigcup_iZ_i|}\le\prod_i e^{a|Z_i|}.
 \tag{15}
\]
Choosing a member containing the prescribed root and then a spanning
tree only overcounts that family. The exact labelled-list factorials
are consistent with (13): the exponential provides the unordered
children factorial, and allowing repeated decorated labels only
enlarges the nonnegative majorant.

Let \(\mathcal A_P\) be the complete compact activity after one of
these connected unions has been formed, with its actual bad core and
source labels still present. Its scalar coefficients have the
envelopes obtained by the joint positive compact integration.
Equations (12)–(15) give

\[
 \boxed{\displaystyle
 \sup_z\sum_{P:\,\mathrm{support}(P)\ni z}
 e^{a|\mathrm{support}(P)|}
       \|\mathcal A_P\|_{\rm env}
 \le\epsilon(g)\le a.}
 \tag{16}
\]

The quadratic factor \(e^{\phi^TV_P\phi/2}\) is not included in the
left-hand bounded envelope; it is carried explicitly with the same
activity. Here \(V_P\) is the sum of its original positive removed
Hessians. Different final supports are disjoint, so these matrices
are block diagonal in the partition required by the positive-cut
Gaussian stability theorem.

Equation (16) is a complete support and source-coefficient statement
before the remaining Gaussian expectation. It is not inferred from
a scalar marginal probability or a two-region covariance.

## 6. Including the proved Gaussian moment cost

For the curved common constants, the separate positive-cut theorem
uses
\[
 p=\frac{340800}{340799},\qquad
 \delta=\frac1{340799}.
 \tag{17}
\]
It bounds the \(L^p\) Gaussian norm of the entire product of positive
cut ratios by
\[
 \delta^{-\operatorname{rank}V/(2p)}
 \le340799^{366|\bigcup_iJ_i|/p}
 \le\prod_i
       \exp\!\left[\frac{29646}{p}\log(340799)\,|D_i|\right].
 \tag{18}
\]
The equality \(366\cdot81=29646\) accounts for all 732 real
coordinates per cell. Hence the same full support proof applies
with
\[
 q_1(g)=
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
 \exp\!\left[
  -\frac{h}{\pi^2}g^{-1/4}
  +324a+729B+\frac{29646}{p}\log(340799)
       \right].
 \tag{19}
\]
This is a scalar majorant for the moment cost that is actually
proved; it does not treat the unbounded insertion as bounded
pointwise. Hermite tensor costs and the remaining connected forest
sum must be included by the Gaussian theorem using (19).

## 7. A fully explicit positive coupling condition

Given any target \(0<\epsilon_0\le a\), equations (12) and (19)
imply \(\epsilon(g)\le\epsilon_0\) as soon as
\[
 q_1(g)\le
       \frac{\epsilon_0}{S_{2a}+389376\epsilon_0}.
 \tag{20}
\]
An explicit sufficient coupling restriction is
\[
\boxed{
 g\le
 \left[
 \frac{h}{
 \pi^2\left[
 244\log\!\left(\frac{\pi^3}{2\sqrt2}\right)
 +324a+729B+\frac{29646}{p}\log(340799)
 +\log\!\left(\frac{S_{2a}+389376\epsilon_0}{\epsilon_0}\right)
 \right]}
 \right]^4.}
 \tag{21}
\]
Every quantity on the right is positive and independent of the
complete lattice volume. The analogous estimate before charging
the Gaussian moment cost simply omits its displayed logarithmic
term. The original positive-cut, coarse-curvature, source-radius
and GOOD-domain conditions remain in force.

## 8. Scope

The actual complete compact bad integrals have now been put into
source-complete activities with a quantitatively small rooted
support sum, and their exact Gaussian cut ratios satisfy the
separately proved uniform moment estimate. The remaining connected
Gaussian theorem must include all GOOD activities, their exclusions
by rough cores, all overlap groupings, and the exact physical
normalization. Applying that theorem to the full interacting
renormalization input class and its scale accumulation is a
separate obligation. No milestone point is assigned by this
bounded support theorem alone.
