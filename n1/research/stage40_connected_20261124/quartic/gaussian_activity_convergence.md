# Actual Gaussian activity convergence with coordinate factorials and stable rough insertions

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

**Contribution attribution.** The compact-complement agent, GPT-6 Astra
Pro, identified the decisive coordinate-multi-index refinement in
Section 2. The root agent supplied the actual simultaneous positive-cut
Gaussian stability. This note supplies the explicit rooted recursion and
the normalized logarithm with their full support bookkeeping.

The result below is an all-order theorem for the exact activity interface.
It allows the actual growing rough-region Gaussian ratios, hard GOOD
cutoffs, every even retained/original source coefficient, and independent
forest Haar variables. It incurs no determinant cost proportional to a
long propagator support. The only cut determinant cost is proportional
to the rank of the actual deleted quadratic form.

## 1. Exact input, supports, and constants

Use the real Gaussian and positive cut matrices of
[stable_gaussian_tensor_forests.md](stable_gaussian_tensor_forests.md):

\[
 \frac1{6816}\mathbf1\le H\le25\mathbf1,\quad C=H^{-1},\quad
 c_0=\frac1{100},\quad q=340800,\quad p=\frac{340800}{340799},
 \quad\delta_0=\frac1{2322885984}.
 \tag{1}
\]

The physical Gaussian coordinate at each nonforest link is its whole
three-vector. At most twelve scalar coordinates have anchors at a fine
vertex. There is no restriction to a color, spin or gauge subspace.

An activity \(F_i\) has an integrated-variable support and a finite
declared support \(Y_i\) of fine vertices. The latter contains every
integrated-variable anchor, original source endpoint and required
background support. It is connected in the declared geometric graph.
Write \(D_i\) for the number of its actual real Gaussian coordinates;
then \(D_i\le12|Y_i|\). Use the fixed incompatibility relation supplied
by the exact activity identity. It must satisfy two conditions:
compatible activities have disjoint integrated-variable supports,
including all forest Haar variables; and every incompatible pair shares
at least one fine anchor in its original declared supports. Extra
original support tags or rough-core exclusion labels may impose
additional incompatibilities under these conditions. Paths subsequently
introduced by Gaussian contractions do not change this original relation.

Group overlap components before using this theorem. Inside every
compatible family, perform the independent normalized Haar integrals
within its activities. The exact compatible product and every source
coefficient are preserved. Haar integration precedes the connected
logarithm.

For every complete scalar coefficient, assume the explicitly verified
envelope

\[
 |F_{i,\zeta}(\phi_i)|
 \le b_{i,\zeta}
       \exp(\phi_i^TV_i\phi_i/2)
       \prod_{b\in B_i}\mathbf1_{\{\text{test block }b\text{ is bad}\}},
 \qquad
 \sum_\zeta(\text{declared weight})\,b_{i,\zeta}\le b_i .
 \tag{2}
\]

Here \(R=g^{-1/8}\), \(V_i\ge0\) is supported on the activity's
actual Gaussian coordinates, and \(B_i\) is a set of disjoint complete
test blocks inside that same support. The latter set can be empty.
A bad test implies that the sum of its squared real coordinates exceeds
\(R^2\); write \(d_b\) for that test block's real dimension. A whole
bad link has \(d_b=3\). A bad coarse cell, meaning at least one of its
244 link norms exceeds \(R\), has \(d_b=732\). Its implication for the
sum of squares suffices; it is not replaced in the exact integral.
Distinct compatible supports give disjoint test blocks. Rough compact variables
already integrated in an activity retain their actual rare factors
inside \(b_i\). All constants and all source coefficients are included.

For every compatible family the **simultaneous** actual positive-cut
condition is

\[
 H-\sum_iV_i\ge\frac1{6816}\mathbf1 .
 \tag{3}
\]

The exact matrix proof in the root packet gives for every covariance
forest interpolation

\[
 C_T^{-1}-p\sum_iV_i\ge\delta_0\mathbf1,\qquad
 \det(1-pC_T\sum_iV_i)^{-1/2}
            \le340799^{\,\sum_i\operatorname{rank}(V_i)/2}.
 \tag{4}
\]

These are checked physical quadratic-form inequalities, not an
assumption on a future interacting propagator.

Define the nonnegative activity weight

\[
 \boxed{
 w_i=b_i\,340799^{\,\operatorname{rank}(V_i)/(2p)}
 \prod_{b\in B_i}
 \left[2^{d_b/(2p)}
       \exp\!\left(-\frac{\delta_0R^2}{4p}\right)\right].}
 \tag{5}
\]

There is no factor exponential in \(D_i\) or in the length of an
unintegrated source/background path in (5). The actual rank is zero
for an ordinary bounded GOOD activity.

## 2. Preserve the coordinate factorial before summing trees

Split \(\phi=\xi+\psi\) with independent covariance \(c_0\mathbf1\)
and \(C-c_0\mathbf1\), and convolve each activity in \(\xi_i\).
Compatibility makes the \(\xi_i\) independent. Apply the exact Gaussian
forest formula to the convolutions.

For an assigned tree edge \(i,j\), covariance differentiation inserts
\[
     \sum_{a\ {\rm in}\ i,\ b\ {\rm in}\ j}
          C_{ab}\partial_{\psi_{i,a}}\partial_{\psi_{j,b}} .
 \tag{6}
\]
Let \(\nu_{i,a}\) count the number of derivatives arriving at scalar
coordinate \(a\) of vertex \(i\). Set
\(\nu_i!=\prod_a\nu_{i,a}!\).
The total derivative order at the vertex is
\(\deg_i=\sum_a\nu_{i,a}\). These are multiplicities of complete
Gaussian coordinates in a calculation, not a deletion of any physical
component.

The one-coordinate degree-\(n\) Gaussian Wick polynomial obeys
\[
             \|H_n\|_{L^q}\le(qe)^{n/2}\sqrt{n!}.
 \tag{7}
\]
One direct proof counts the pairings of its \(qn\) Wick slots:
there are at most \((qn)^{qn/2}\), and \(n^n\le e^n n!\).
The absolute moment is computed using \(q/2\) copies and their
conjugates; \(q\) is even. Distinct coordinates of \(\xi\) are independent.
Therefore the exact multi-index bound is
\[
 \left\|\prod_aH_{\nu_{i,a}}\right\|_{L^q}
                       \le(qe)^{\deg_i/2}\sqrt{\nu_i!}.
 \tag{8}
\]

Apply Hölder once to the entire joint forest integral in \(\xi,\psi\).
Its first factor contains just the Wick polynomials; all their
coordinates are independent. Its second factor is the Gaussian
expectation under \(C_T\) of the product of the absolute activities to
power \(p\). Equation (2) bounds the latter by the exact tilted Gaussian
with precision \(C_T^{-1}-p\sum_iV_i\), times the determinant in (4).

That tilted covariance is at most \(\delta_0^{-1}\mathbf1\). If the
compatible family carries \(k\) disjoint test blocks, the exponential
Markov bound on all their coordinates gives
\[
 \mathbb P_{\rm tilted}
       \bigl(\text{all }k\text{ blocks are bad}\bigr)
       \le2^{(\sum_b d_b)/2}e^{-\delta_0R^2k/4}.
 \tag{9}
\]
Indeed its exponential moment at \(\delta_0/4\) is at most
\(2^{(\sum_b d_b)/2}\). The mean remains zero because the tilt is
quadratic. No independence of the test blocks is asserted or needed.
A test may overlap a quadratic cut collar inside the same activity;
(4) still controls its full joint tilted law. The exponent after
Hölder has the exact denominator
\[
       \frac{4p}{\delta_0}
          =4\cdot6816\cdot340800=9291571200.
\]

Combining (4), (8), (9) and all convolution factors proves this fixed
positive majorant for every assigned tree contribution:

\[
 \boxed{\qquad
       \prod_i w_i\sqrt{\nu_i!}\,
       \prod_{\{i,j\}\ {\rm tree\ edge}}
                         \left[(34080000e)|C_{a_i a_j}|\right].
       \qquad}                                             \tag{10}
\]

For complete source-valued activities, first apply this scalar bound to
each product of coefficients and then sum the actual envelopes in
(2). The product of their sums is exactly the bound in (10). No
Hilbert-space estimate for an arbitrary Banach-valued norm is used.

Replacing \(\nu_i!\) by \(\deg_i!\) before the coordinate sums would
lose the useful structure. The following recursion keeps (10) intact.

## 3. Explicit covariance row and path-root budgets

Choose a positive geometric parameter \(a\le1\). For each scalar pair
fix a shortest periodic fine-lattice path between their anchors. Give
each forest edge the path weight \(e^{a\operatorname{dist}}\). Define
\[
 \begin{aligned}
 \mathcal B&=\sup_u\sum_v
       (34080000e)|C_{uv}|e^{a\operatorname{dist}(u,v)},\\
 \mathcal B_{\rm root}&=\sup_x\sum_{u,v}
       (34080000e)|C_{uv}|e^{a\operatorname{dist}(u,v)}
                \mathbf1_{\{x\text{ on the assigned path }u\to v\}} .
 \end{aligned}                                             \tag{11}
\]

The indices \(u,v\) in (11) are scalar gauge coordinates; \(x\) is a
fine vertex. Both quantities are finite uniformly in volume. To see
this directly from the actual quadratic form, its scalar row sum is
at most 6400 and its fine-anchor range at most twenty. Put
\[
 \kappa=\frac1{3489792000}=\frac1{512000\cdot6816}.
 \tag{12}
\]
Exponential conjugation costs at most
\(6400(e^{20\kappa}-1)\le256000\kappa=1/(2\cdot6816)\).
The complete inverse therefore obeys
\(|C_{uv}|\le13632e^{-\kappa\operatorname{dist}(u,v)}\).
For \(0<a<\kappa\), sufficient explicit versions of (11) are
\[
 \begin{aligned}
 \mathcal B&\le
    12(34080000e)\,13632
      \left(\frac{1+e^{-(\kappa-a)}}{1-e^{-(\kappa-a)}}\right)^4,\\
 \mathcal B_{\rm root}&\le
    144(34080000e)\,13632
      \left(\frac{1+e^{-(\kappa-a)}}{1-e^{-(\kappa-a)}}\right)^8 .
 \end{aligned}                                             \tag{13}
\]
For the second inequality, a vertex on the assigned shortest path
satisfies
\(\operatorname{dist}(u,v)=\operatorname{dist}(u,x)+
\operatorname{dist}(x,v)\). Periodic sums are bounded by the same
infinite-cover sums.

At a fixed real background these paths express the spatial norm. If
actual background-dependent coefficient support is asserted, use its
proved connected covariance atoms instead, and replace (11) by their
complete coefficient row and interior-root budgets. Endpoint decay
alone does not assert such functional dependence. The recursion below
uses only those two budgets and remains unchanged.

## 4. Rooted coordinate messages and arbitrary support sizes

Suppose the actual input activities have the rooted weight

\[
 \varepsilon=
       \sup_x\sum_{i:\ x\in Y_i}w_i e^{2a|Y_i|}.
 \tag{14}
\]
This sums over every activity label, including all overlap-grouped
ones. It is not a bound only for one chosen support size.

In a tree with one marked external edge, keep its scalar coordinate
at the root activity uncontracted. Bound all children recursively by
their nonnegative majorants (10), allowing repeated and incompatible
children only to obtain an upper bound. The resulting formal power
series have nonnegative coefficients. The tree of depth zero starts
the monotone recursion; finite-depth estimates suffice for the limit.

Assume that the sum of incoming child messages at each scalar
coordinate, before one covariance contraction, is at most
\(\varepsilon\). Equation (11) then bounds the incoming argument at
every scalar coordinate by
\[
                         t_u\le\mathcal B\varepsilon .
 \tag{15}
\]

For a root activity \(i\), expand the unordered child list. The
factor \(1/k!\) for \(k\) children combines with the multinomial
count of their landing coordinates to give exactly \(1/\nu!\).
If the parent edge lands at coordinate \(u\), the sum of its
coordinate factorials is consequently

\[
 w_i e^{a|Y_i|}
 \left[\sum_{n\ge0}\frac{\sqrt{(n+1)!}}{n!}t_u^n\right]
 \prod_{v\ne u}
 \left[\sum_{n\ge0}\frac{t_v^n}{\sqrt{n!}}\right].
 \tag{16}
\]

The factor \(e^{a|Y_i|}\) pays the activity's own geometric support;
the covariance paths were already weighted in (11).
For \(0\le t\le1/2\), the two scalar series satisfy

\[
 \sum_{n\ge0}\frac{t^n}{\sqrt{n!}}
       \le\frac1{1-t}\le e^{2t},
 \qquad
 \sum_{n\ge0}\frac{\sqrt{(n+1)!}}{n!}t^n
       \le\frac1{(1-t)^2}\le e^{4t}.
 \tag{17}
\]
In the second estimate
\(\sqrt{n+1}/\sqrt{n!}\le n+1\).
Thus (16) is at most
\[
       w_i e^{a|Y_i|}
          \exp\!\left(4D_i\mathcal B\varepsilon\right)
       \le w_i e^{a|Y_i|}
          \exp\!\left(48|Y_i|\mathcal B\varepsilon\right).
 \tag{18}
\]

The explicit sufficient condition

\[
              \boxed{48\mathcal B\varepsilon\le a}
 \tag{19}
\]

also implies \(\mathcal B\varepsilon\le1/2\), since \(a\le1\).
Under (19), summing (18) over every activity containing the external
coordinate gives at most \(\varepsilon\), by (14). The depth
induction therefore closes. This proves the bound for the full
all-order parent-edge messages.

For a root with no parent edge, only the first series in (17) occurs
at every scalar coordinate. Its bound is smaller than (18).
If the root fine vertex belongs to at least one original declared
support, sum over the possible marked root activities. The total
Gaussian connected activity is at most \(\varepsilon\).
If a root lies instead on an added covariance path, mark one such
edge and split the tree there. Each of its two messages is at most
\(\varepsilon\). Summing its two endpoint coordinates gives at most
\(\mathcal B_{\rm root}\varepsilon^2\).
Counting both edge orientations only overcounts this nonnegative
majorant.

Consequently the Gaussian connected component activities \(z_\gamma\)
obey the explicit full rooted estimate

\[
 \boxed{\qquad
 \sup_x\sum_{\gamma:\ x\in Y_\gamma}
             \|z_\gamma\|e^{a|Y_\gamma|}
       \le\varepsilon+\mathcal B_{\rm root}\varepsilon^2 .
       \qquad}                                             \tag{20}
\]

Here \(Y_\gamma\) is the connected union of its original declared
supports and its assigned covariance paths or actual covariance
supports. The bound controls arbitrarily large supports: the
coordinate series (17), not a fixed-degree tree count, supplies
that control.

## 5. The actual compatible gas, its logarithm, and zero-free normalization

For any finite compatible family, the exact Gaussian forest formula
splits into its connected components. Group all terms belonging to the
same components. Since the Gaussian covariance between different forest
components is zero, their integrals factor. Their already performed
independent Haar integrals factor as well. This gives the exact gas

\[
       Z=\sum_{\{\gamma_1,\ldots,\gamma_n\}\ {\rm compatible}}
                                      z_{\gamma_1}\cdots z_{\gamma_n},
 \tag{21}
\]

including its empty-family term one. Two components in (21) are
compatible exactly when every pair of their original activities is
compatible under the unchanged input relation. Their integrated
variables are consequently disjoint. An intersection of newly added
connecting paths alone is not declared an exclusion. This retains
every original source/support tag and rough-core exclusion, and retains
the original partition function.

Impose also

\[
       \boxed{\varepsilon+\mathcal B_{\rm root}\varepsilon^2
                                               \le a/2.}
 \tag{22}
\]

Here is the full normalization argument. Give an activity the size
penalty \((a/2)|Y_\gamma|\), and first multiply its absolute norm
by \(e^{(a/2)|Y_\gamma|}\) to reserve the same final support weight.
For a fixed component \(\gamma_0\), every incompatible component
contains an original incompatible pair and hence shares a fine anchor
in \(Y_{\gamma_0}\), by the second input condition. Equations (20)
and (22) therefore give

\[
 \sum_{\gamma\not\sim\gamma_0}
       \|z_\gamma\|e^{(a/2)|Y_\gamma|}
                        e^{(a/2)|Y_\gamma|}
          \le(a/2)|Y_{\gamma_0}|.
 \tag{23}
\]

This is the rooted-tree convergence criterion for the hard-core Mayer
series. One can prove it directly. The absolute connected hard-core
coefficient is bounded by the sum of its spanning trees. Rooting a tree
at \(\gamma_0\), its children carry the exponential generating factor
\(1/k!\). Induction using (23) bounds the entire rooted child sum
by \(\exp[(a/2)|Y_{\gamma_0}|]\). Thus the connected series and all
its rooted coefficient sums converge absolutely. The hard-core
tree inequality follows from the forest identity in the primary
reference, or from its deletion--contraction proof; it applies to the
ordinary scalar incompatibility factors \(0\) and \(-1\).

For finite activity cutoffs, the formal Mayer identity is obtained by
expanding the exponential of connected graphs. Absolute convergence
now justifies every regrouping, including the limits of the cutoffs.
Consequently
\[
                          Z=\exp(W)
 \tag{24}
\]
in the complete even coefficient algebra, with \(W\) its convergent
connected series. Its complete rooted coefficients have final positive
support weight \(a/2\) and bound at most the right side of (20).
Equation (24) proves invertibility of \(Z\); in particular its scalar
body has no zero throughout the strict complex activity domain defined
by (14), (19), (22). Its inverse is \(\exp(-W)\).

The connected branch is fixed by the empty-activity value \(W=0\).
For the actual positive real scalar input it is the ordinary real
logarithm of the same actual normalization. No denominator from an
independent extensive comparison is inserted.

All even Grassmann degrees and every original source contact are in
this algebra. Marking any finite family of coefficients preserves the
same absolutely convergent graph identities and their connected
supports. Ordinary analytic marks are recovered at their declared
positive radii by their exact Cauchy coefficient factors. This is an
all-order coefficient assertion, not a fourth-order truncation.

## 6. Matching the physical activities remains explicit

The Gaussian covariance, the simultaneous cut stability, the coordinate
factorials and the complete normalizer have now been proved with fixed
constants. To apply (24) to the physical compact density, its exact
overlap-grouped activity representation must satisfy (2), (3), (14).
In particular:

* Rough scalar and source coefficients retain their actual compact
  integrals and their rare factors inside \(b_i\).
* A propagator path or a background support can enlarge \(Y_i\) without
  enlarging the actual Gaussian coordinate count or the rank in (5).
* The coefficientwise compact envelopes are required, not only a
  pointwise source norm after cancellation.
* In a coarse-cell estimate each full cell is lifted to its 81 fine
  vertices before comparing its support exponent with \(2a\) in (14).
* Source-only reference terms carrying forest variables stay inside
  the activity expectations; an orbit-independent retained Gaussian
  may be factored exactly with its complete coefficients.

The activity matching and its explicit small coupling bound are supplied
by the separate compact and source packets. The present theorem states
the numerical conditions they must actually meet. It does not infer
those conditions solely from scalar marginal tails, and it never divides
by a physical retained Pfaffian.
