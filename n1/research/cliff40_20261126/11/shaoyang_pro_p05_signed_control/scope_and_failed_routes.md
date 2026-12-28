# Why optimizing a spatial lift alone does not give the tuned limit

Human operator Guo Shaoyang; derivation ChatGPT GPT-6 Astra Pro, /root.
Input main e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
This note concerns the price of a specified comparison proof. It is not a
lower bound on physical total variation.

## 1. Earlier routes were checked before selecting the new one

Mass reflection, the physical transfer denominator, its O(Vt) loss,
first-order negative-sector suppression, and the four-low-mode weighted tail
are already in
n1/research/shaoyang-verified-evidence-20261126/C14/.
They are inherited inputs, not new results. Dropping the reflected determinant
attenuation is invalid as a route to a bounded limit: the archived
reflection_scaling_denominator_bridge gives even sign-positive flat fields
with extensive attenuation.

The original negative_mass_spectrum comparison already improves the scale to
Nu+Vu^(5/2), using a large projection threshold. The new ramp reduces its
constants and supplies a usable explicit original-measure inequality. It
retains that scale. The following calculation proves that optimizing its
parameters cannot remove the bulk power *within this pointwise slice method*.

## 2. Exact lower cost on an actual flat spatial slice

Use the ramp family in ramp_lift.md:
\[
 N\ge3,\quad V=N^4,\quad c_0>0,\qquad
 B=2(u-(1-a)W_{\rm sp})_+,\quad u=t+c_0/V,\quad
 9/16<a<1,\quad 0\le t<1,\quad 0<u\le1.
\]
The physical canonical slice matrix is \(b=1-t+W_{\rm sp}\).
Let \(c_{\rm slice}\) be a number valid in the multiplication-operator
inequality \(F_*\preceq c_{\rm slice}F_{-t}\) for **all** spatial link fields.

At identity spatial links, every scalar momentum mode
\(|n_i|\le r:=\lfloor N\sqrt u/8\rfloor\) has
\[
 w(n)=2\sum_{i=1}^3\sin^2(\pi n_i/N)
 \le6\pi^2r^2/N^2\le u ,
\]
because \(6(22/7)^2<64\). These are distinct torus representatives since
\(r\le N/8\). There are \(6(2r+1)^3\) such canonical modes, keeping both
canonical spin components and all three adjoint colors. Each has
\[
 B(n)\ge2au,\qquad b(n)\le1+u .
\]
The empty occupation sector of the two diagonal middle Fock factors therefore
has ratio at least
\[
 c_{\rm slice}\ge
 \left(1+\frac{2au}{1+u}\right)^{6(2r+1)^3}.                 \tag{1}
\]
The actual common pairing congruence is invertible, so it preserves the least
possible comparison constant; it cannot remove this lower bound. The ramp and
the finite-dimensional generalized eigenvalue ratio depend continuously on the
spatial links. Thus (1) also bounds the essential supremum if the multiplication
inequality is required only Haar-almost everywhere: fields arbitrarily near
identity have positive Haar neighborhoods with ratios arbitrarily close to (1).

For \(0<u\le1\), \(0<a<1\), \(\log(1+x)\ge x/(1+x)\) gives
\[
 \log\left(1+\frac{2au}{1+u}\right)
 \ge \frac{2au}{1+u+2au}\ge\frac{au}{2}.
\]
Also \(2\lfloor q\rfloor+1\ge q\) for \(q\ge0\). Consequently
\[
 N\log c_{\rm slice}
 \ge \frac{3a}{512}Vu^{5/2}
 >\frac{27}{8192}Vt^{5/2}.                                \tag{2}
\]
This is uniform over the entire ramp family that meets the proved source
budget, even if \(a,c_0\) are selected separately at each regulator.
The strict final inequality can be weakened to non-strict at \(t=0\).

Equation (2) is a new, explicit obstruction for the improved ramp family.
For a proposed sequence \(t\asymp1/\log N\), the bound used by a proof which
first takes the worst slice field and occupation and then repeats that
constant N times necessarily becomes extensive. Improving the Green constant
or choosing the best fixed heat time changes constants; this same argument
still applies whenever \(a\) is kept away from zero.

This says nothing about a lower bound on \(Z_*/Z\) or \(Z_{\rm abs}/Z\):
integrating the gauge field, using occupation response, or comparing complete
transfer operators can have cancellations that a pointwise multiplication
bound discards. In particular the actual flat physical Pfaffian can remain
positive. No independent negative-cell factorization or thermal-limit
counterexample is inferred.

## 3. First missing estimate after this packet

The original root question and the pinned conditional scalar root remain
different problems. To close the physical C14 gate along an independently
established logarithmic tuned trajectory, one needs an original-measure
estimate that avoids paying the empty-occupation flat low modes everywhere.
Examples of precise remaining inputs in this packet are:

* Bound the negative-event weighted truncated singular product in
  spin_trace_bound.md, with its original signed denominator.
* Bound the same-radius maximum of complementary reflected Gram determinants
  in source_gram_bound.md, keeping their attenuation inside the expectation.
* Replace the worst slice multiplication price in (1) by a verified integrated
  occupation/spectrum response, for the same physical thermal transfer.

No pure-gauge probability, action value at the N=432 witness, or fixed-box
average sign supplies these. The quantitative negative neighborhood is used
only to exclude exact sign positivity at that finite regulator.
