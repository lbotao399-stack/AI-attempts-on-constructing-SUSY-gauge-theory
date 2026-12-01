# Multi-pivot restoration with exact normalized mixed contacts

The paired-cap/full-heat hybrid admits a near-identity exact
restoration which does not require a finite spin cutoff. Its cost for
many pivots measures the pivotwise probability deficits and the
supports of the differentiated predictors, rather than the signed
history's total variation. The correction is not evaluation of the
uncorrected observable on the cap.

Fix the exterior and the source parameters \(s_1,s_2\).
At each selected terminal pivot \(i\) assume the independent
conditional full heat \(\mu_i\) and normalized adaptive hybrid
\(\nu_i\) of CENTER_PAIRED_TERMINAL_CAP.md. The independence means
that center and predictors are functions of the frozen exterior,
not of another selected pivot. Let
\(\Delta_i=\mu_i-\nu_i\) be the signed difference of the two
probability functionals (total mass zero), and define the linear
operator on marks
\[
 ({\cal R}_i F)(V_1,\ldots,V_k)
 =F(V_1,\ldots,V_k)
 +\int F(V_1,\ldots,W_i,\ldots,V_k)\,d\Delta_i(W_i).
\]
The second term is independent of \(V_i\).
This holds for Banach-valued bounded continuous marks, or bounded
measurable strongly integrable marks. In particular it can be
applied to fixed fusion channels before sign sums. One has
\(\nu_i{\cal R}_i=\mu_i\) and \({\cal R}_i1=1\).
For distinct pivots the operators commute. For \(F\) depending on
the pivot subset \(S\), the complete restoration is
\[
 {\cal R}_S=\prod_{i\in S}{\cal R}_i,\qquad
 (\otimes_i\nu_i){\cal R}_S F=(\otimes_i\mu_i)F .
\]
This is exact for every frozen exterior and parameter, with the same
original normalization and arbitrary signed fine polynomial
coefficients when integrated back. In particular all first and mixed
derivatives, including the hybrid-switch derivatives, are restored
by differentiating the displayed identity, not discarded.
It has no spin restriction and does not divide by the weight of a
fallback term even when the latter is exactly zero. For two marks
on disjoint pivot sets their ordered product factors under
\({\cal R}\) into the ordered product of their separate corrections,
including for operator-valued marks. On coincident pivots one must
correct the full fused product. The gauge covariance follows by Haar
change of variables in the added term at each frozen history.

## Quantitative mixed estimate

Use the total variation norm of a scalar signed measure as an
operator on bounded scalar functions (hence twice the usual
probability distance). Write
\[
 a_i=\|\Delta_i\|,\quad b_{i,j}=\|\partial_j\Delta_i\|,
 \quad c_i=\|\partial_{12}\Delta_i\|.
\]
Only pivot indices in \(S\) enter the following sums. Set
\(A=\sum a_i,\ B_j=\sum b_{i,j},\ C=\sum c_i\).
For arbitrary bounded \(C^2\) marks the sup norm obeys
\[
\begin{aligned}
 \|({\cal R}_S-I)F\| &\le (e^A-1)\|F\|,\\
 \|\partial_j[({\cal R}_S-I)F]\|
 &\le (e^A-1)\|F_j\|+e^A B_j\|F\|,\\
 \|\partial_{12}[({\cal R}_S-I)F]\|
 &\le (e^A-1)\|F_{12}\|
   +e^A\big[B_1\|F_2\|+B_2\|F_1\|
      +(C+B_1B_2-\sum_i b_{i,1}b_{i,2})\|F\|\big].
\end{aligned}
\]
Indeed the product norm is bounded by \(\prod_i(1+a_i)\le e^A\);
the mixed differentiated product contains a same-pivot mixed
derivative or two first derivatives on distinct pivots. These
claims apply in the operator norm as well as the scalar norm.
The partition factor need not be close to an unsigned density.

For the prescribed adaptive hybrid, on the support of its switch
or switch derivatives the nearest center is within \(r_i/2\).
Writing \(\epsilon_i=C_0e^{-c_0\kappa_i r_i^2}\) and
\(K_i=1+\kappa_i+r_i^{-1}\), previous one-pivot normalization and
switch estimates imply
\(a_i\le C\epsilon_i\), \(b_{i,j}\le C K_i\epsilon_i\), and
\(c_i\le C K_i^2\epsilon_i\) for bounded fixed-strength predictor
responses. If the predictor and the frozen center at \(i\) do not
depend on \(s_j\), then \(b_{i,j}=c_i=0\). For a disjoint pair of
source supports \(J_1,J_2\), the mixed log correction is not
extensive in all \(S\): \(C=0\), while the product term involves
the two support-restricted sums \(B_1,B_2\). Even with coincident
sources only their actual dependent pivots enter \(C\); all
other pivots are charged only through \(A\). If \(A=o(1)\),
this is a near-identity correction with no extra factor
exponential in the original space-time volume. In particular,
at fixed \(\kappa_i\asymp\log N\) and radii proportional to
\(\sqrt{\log\log N/\log N}\), it accommodates a fixed
polylogarithmic number of pivots by choosing the radius
constant sufficiently large. It does not establish near identity
for a polynomial number of pivots with that radius.

## Exact scope for a native signed Ward use

Exact restored coefficients do not need control on signed cancellations.
To **drop** a restoration remainder quantitatively in the original
normalized pairing, it suffices to represent each residual as an
actual bounded insertion in a positive native AP trace, with ordered
unit-time thermal factors of total length \(N\). Explicitly, for
\(T\ge0\), \(Z=\operatorname{Tr}T^N\), and nonnegative \(a_i\) summing
to \(N\), Schatten Hölder gives
\[
 {1\over Z}\left|\operatorname{Tr}
 (T^{a_1}M_1\cdots T^{a_k}M_k)\right|
 \le\prod_i\|M_i\|.
\]
The sum of power exponents is exactly one, so the \(Z\) factors
cancel. For two independent physical histories apply the same
argument in their tensor trace to factorizable words, or to
synchronized positive heat factors on the tensor Hilbert space
when the two original clocks agree. This does not turn an
arbitrary frozen full-history scalar residual into an operator
of the indicated norm. In particular replacing a highly
canceling signed classical integral by its total variation
would not certify the Ward scale. Even if this trace criterion
is met, a lower margin for the original Wronskian is required
to convert the absolute bound into a relative one.
No continuum or score gate is closed here.

## Sequentially dependent predictors: exact backward repair

If the selected pivots are not conditionally independent but are
generated in a fixed triangular order, let \(\mu_i(\cdot\mid
V_{<i})\) and \(\nu_i(\cdot\mid V_{<i})\) be their two local probability
kernels on each common prefix. Operators act on functions of full
prefixes by integrating from right to left. Set \(G_i=\mu_{i+1}
\cdots\mu_k F\), a function of \(V_{\le i}\), and in the final
observable insert the corrections as functions of their prefixes:
\[
 \widehat F=F+\sum_{i=1}^k(\mu_i-\nu_i)G_i .
\]
This is expressed under the hybrid law over the same full output
variables; the \(i\)-th summand is constant in \(V_i,\ldots,V_k\)
and evaluated with the actual earlier output prefix. Then
\[
 \nu_1\cdots\nu_k\widehat F
 =\nu_1\cdots\nu_k F+
     \sum_i \nu_1\cdots\nu_{i-1}(\mu_i-\nu_i)
                     \mu_{i+1}\cdots\mu_k F
 =\mu_1\cdots\mu_k F .
\]
Thus exact mixed normalized coefficients survive even when an
earlier pivot feeds a later predictor, provided the original
conditional kernels are available on the same prefix space.
In operator sup norm the correction is at most \(A\|F\|\)
uniformly (supremum over prefixes for each \(a_i\)). In derivative
bounds the later original kernels can differentiate through
\(G_i\), and therefore a single independent-pivot support count
cannot be used blindly. Explicitly put
\(J_{i,j}=\sum_{h>i}\|\partial_j\mu_h\|\) and
\(J_{i,12}=\sum_{h>i}\|\partial_{12}\mu_h\|\),
with uniform prefix norms. Then
\[
\begin{split}
\|\partial_{12}(\widehat F-F)\|
\le\sum_i \big[
 c_i\|F\|
 &+b_{i,1}(\|F_2\|+J_{i,2}\|F\|)
 +b_{i,2}(\|F_1\|+J_{i,1}\|F\|)\\
 &+a_i(\|F_{12}\|+J_{i,1}\|F_2\|+J_{i,2}\|F_1\|
                 +(J_{i,12}+J_{i,1}J_{i,2})\|F\|)\big].
\end{split}
\]
Differentiate the finite product of normalized later operators;
the last product of sums overcounts same-pivot choices harmlessly.
The price of this more general repair is integration against
the later **full** kernels inside each backward mark. It is a
normalized exact identity, not an efficiency claim or a
multiplicative correction for dependent source supports.
