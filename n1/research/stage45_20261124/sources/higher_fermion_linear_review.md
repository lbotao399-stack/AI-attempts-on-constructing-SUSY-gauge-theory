# Independent AI review of the complete higher-fermion linear bound

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic.
Author reviewed: GPT-6 Astra Pro, coordinating agent.
Parent: Issue 72. This is an AI review, not external human refereeing.

Reviewed in full:
[complete_higher_fermion_linear_bound.md](../complete_higher_fermion_linear_bound.md).
The complete inverse and fine-row mean inputs were checked against
the separately reviewed grouped covariance and free-mean proofs.
The statement is accepted at its expressly flat, source-free
linearized scope.

## 1. Every input and retained degree

For a canonical input monomial of degree \(p\), selecting the \(r\)
rows that remain in the full conditional mean has exactly
\(\binom pr\) possibilities. The complementary entire covariance
moment is one Pfaffian. Its Gram bound is
\((327L)^{(p-r)/2}\); an additional pairing factorial would be
incorrect. Odd complementary degree gives zero and can be included
in the positive majorant.

The input factor is \(h^p\); the \(r\) retained rows supply
\(h^r\alpha^r\). Therefore the exact positive majorant is
\[
\binom pr\alpha^r
 \left(\frac{\sqrt{327L}}h\right)^{p-r},
\]
as in (6). Expanding the full row products and collecting canonical
Grassmann monomials adds no factorial: repeated output generators
vanish, and collecting equal monomials can only reduce this
absolute majorant.

The identity
\[
\binom p4\binom{p-4}{r-4}
 =\binom pr\binom r4
\]
proves (7) for all \(p,r\) in its range. The estimate sums every
retained degree at least four. It makes no volume-independent
upper bound on the incoming degree and leaves all lower-degree
output coefficients in the exact Gaussian expectation.

## 2. Full root and translation counting

The cell image of a connected fine-site support is connected and
has no more vertices than that support. Attach the entire
coarse coordinate path for each retained row. The union's support
weight is bounded by the product of the original and attached
weights.

If the output root belongs to the original cell image, one of its
\(L^4\) fine sites is an admissible incoming root. Summing all
those rooted incoming bounds pays that case.

If the root belongs to an attached path, fix the chosen leg,
its relative displacement, and a vertex of its coordinate path.
These fix the input cell's translation. Its \(L^4\) fine offsets
are again the only fine-volume multiplicity. The incoming
monomial contains that leg's fine site, so the corresponding
sum is bounded by the original rooted input norm. The sum
over path vertices is already included in (4). All other
leg endpoints remain summed by the incoming norm.

There are at most \(p\) choices of the attached leg. Thus the
combined root cost is \((p+1)L^4\), not \(L^{4r}\).
The factor twelve in (4) retains all spinor and color entries,
and the stated lattice moments bound both ordinary and
root-weighted row sums before the fine-offset supremum.

## 3. Uniform degree sum and choice of grouping

The common radius gives \(\beta<1/2\).
For \(\alpha\le1/16\), the relevant positive series is
\[
\sum_{p=4}^{\infty}(p+1)\binom p4 q^{p-4}
 =\frac5{(1-q)^6},\qquad q=9/16.
\]
The exact inequality is
\[
5\cdot16^6=83886080
 <1024\cdot7^6=120472576.
\]
This proves the complete degree-independent constant \(1024\).
Consequently the overall factor is
\[
1024L^4\bigl[C_{\rm row}(a)L^{-3/2}\bigr]^4
 =1024C_{\rm row}(a)^4L^{-2}.
\]
The two nontrivial restrictions in (12) are precisely sufficient
for \(\alpha\le1/16\) and for this last factor to be at most
one half. Selecting the initial support exponent before \(L\)
avoids a circular parameter choice.

## 4. Covariance and background-support boundary

At this flat calculation the complete background is frozen.
The covariance is a numerical matrix. Its full Pfaffian Gram
bound can therefore be used without attaching a separate
functional gauge support to each covariance entry.
Every contracted fine position remains in the original declared
support. All mean paths and their periodized windings are
retained in the attached positive cover sums.

This argument does not construct connected Taylor atoms for the
background dependence of the covariance. At a variable curved
background, assigning only endpoint paths to the numerical
Gram estimate would not establish that functional locality.
The note explicitly requires the complete inverse, stationary
substitution and normalized gauge-support map before such an
extension. That qualification is necessary and is preserved
in this acceptance.

The logarithmic derivative identity at interaction zero retains
the complete scalar and lower fermion degrees, including the
known quartic-to-mass response. Original source contacts remain
in the underlying exact completion, but the estimate under
review acts on its source-free interaction coefficient. It is
not a bound on the physical source hierarchy.

Thus the complete flat linearized higher-fermion contraction is
proved. The nonlinear logarithm, scalar compensation,
all extracted relevant channels, rough histories, joint
complex-mass domain and actual next-input membership remain
separate. No C14 or C15 completion follows from this lemma.
