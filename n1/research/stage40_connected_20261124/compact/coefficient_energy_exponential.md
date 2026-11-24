# Individual exponential coefficient envelopes from a finite energy reserve

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is the coefficientwise interface between the full guarded action and
the Gaussian forest estimate. It keeps a separate scalar envelope for each
canonical coefficient and each connected support before taking an integral
or an \(L^p\) norm.

## 1. Exact ordered lists and their envelopes

Fix one original physical atom \(\ell\). Its full centered perturbation is
the \(Q_\ell\) of
[local_staircase_analytic_reference.md](local_staircase_analytic_reference.md).
Index its complete coefficient/support atoms by their actual canonical
coefficient and support labels. Suppose each has a scalar nonnegative
energy envelope \(\lambda_{\ell,\zeta,Y}\) such that
\[
 |(Q_\ell)_{\zeta,Y}(v)|
       \le\lambda_{\ell,\zeta,Y}
                              \sum_{f\in W_\ell}|v_f|^2.
 \tag{1}
\]
Every \(Y\) contains the original connected fine guard \(W_\ell\), as
well as all coarse supports of that coefficient. The weighted absolute
coefficient sum of these nonnegative envelopes is denoted by
\(\lambda_\ell\). The same radius and support weights are used in every
product below. They are submultiplicative under coefficient convolution
and connected support union.

Use the exact entire exponential
\[
 e^{-Q_\ell/g^2}-1
   =\sum_{k\ge1}\frac{(-1)^k}{k!}
            \prod_{j=1}^{k}\left(\sum_{\zeta,Y}
                       (Q_\ell)_{\zeta,Y}/g^2\right).
 \tag{2}
\]
The factors in (2) are ordered. Canonical coefficient multiplication is
performed only after this equality; equal monomials and overlapping
supports are all retained with their exact multiplicities.

For \(x\ge0\), every \(\kappa>0\), and every integer \(k\ge1\), the
positive exponential series gives the exact elementary inequality
\[
                       \frac{x^k}{k!}\le\kappa^{-k}e^{\kappa x}.
 \tag{3}
\]
Apply this with
\(x=g^{-2}\sum_{f\in W_\ell}|v_f|^2\). The individual ordered list
in (2) has a scalar coefficient envelope
\[
 \left[\kappa^{-k}\prod_{j=1}^k
                   \lambda_{\ell,\zeta_j,Y_j}\right]
       \exp\!\left[\frac\kappa{g^2}
                         \sum_{f\in W_\ell}|v_f|^2\right].
 \tag{4}
\]
This is valid before any coarse coefficients or supports are summed and
uniformly over the complete original real compact integration cycle.

If \(\lambda_\ell<\kappa\), summing the separate envelopes in (4)
gives the finite budget
\[
 \boxed{\displaystyle
 b_\ell\le\frac{\lambda_\ell/\kappa}
                         {1-\lambda_\ell/\kappa}.}
 \tag{5}
\]
In good variables \(v=g\phi\), the exponential in (4) is exactly
\(\exp(\phi^TV_\ell\phi/2)\), with
\[
                          V_\ell=2\kappa I_{W_\ell}\ge0.
 \tag{6}
\]
When a subset of the variables is integrated compactly as a rough core,
the same envelope splits into its compact-core factor and its remaining
Gaussian factor. The original integral is unchanged.

## 2. Complete rooted coefficient sum

Let \(\lambda_{\rm root}\) be the full rooted sum of (1), with both
the finite guard roots and remote stationary/coarse roots retained. Suppose
\(\sup_\ell\lambda_\ell/\kappa\le r<1\). A root of a support union
in an ordered list belongs to at least one of its \(k\) factors.
Marking that factor and summing the remaining positive lists therefore
gives
\[
 \boxed{\displaystyle
 \sup_x\sum_{\ell,\,\zeta,Y:\,x\in Y}
                 \operatorname{weight}(\zeta,Y)b_{\ell,\zeta,Y}
       \le\frac{\lambda_{\rm root}}
                                  {\kappa(1-r)^2}.}
 \tag{7}
\]
The geometric derivative is exactly
\(\sum_{k\ge1}kr^{k-1}=(1-r)^{-2}\). The estimate counts every
root placement; no support is silently replaced by its finite integration
footprint.

There are at most \(732\cdot7^4=1757532\) real Gaussian coordinates
in one guard. Its Gaussian moment rank charge is therefore at most
\[
                (q-1)^{1757532/(2p)},\qquad p=q/(q-1).
 \tag{8}
\]
Multiplying (5)–(7) by this fixed constant pays the diagonal matrix (6).
The exponent in (8) is independent of any remote source or coarse
support attached to the same activity. Shrinking the full displacement
and coarse radii makes (7) times (8) smaller than any prescribed positive
constant, because the energy budget in the local reference theorem tends
to zero with that simultaneous reduction.

## 3. Simultaneous reserve and the complete compact tail

Choose the fixed per-physical-atom reserve (18) of the local reference
theorem. The exact product contains each physical factor (2) at most
once. Its selected diagonal matrices therefore obey that theorem's
simultaneous bound (19), even after activities are coalesced by their
complete declared supports.

For the compact part, write \(D\) for the actual bad cells, meaning
that at least one original nonforest link in each cell has
\(|v_e|>gR\), with \(R=g^{-1/8}\). The total compact growth from all
selected factors (4) is at most
\[
                    \frac{h}{16\pi^2g^2}
                         \sum_{e\in D}|v_e|^2.
 \tag{9}
\]
The positive reference on-site term is
\(2h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2\). The exact chord bound
therefore leaves at least
\(31h\sum_{e\in D}|v_e|^2/(16\pi^2g^2)\) after (9).
Reserve \(h/(2\pi^2)\) for each bad-cell event and \(h/\pi^2\)
for the compact Gaussian integral; their sum is smaller than \(31h/(16\pi^2)\).
Thus the complete compact on-site integral, divided by the original
dummy-Gaussian normalization, is bounded per bad cell by
\[
 \boxed{\displaystyle
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
                     \exp\!\left[-\frac{h}{2\pi^2}g^{-1/4}\right].}
 \tag{10}
\]
For clarity, the exact physical dummy normalization per cell is
\[
 \left[\frac{g^3}{16\pi^2}\left(\frac{2\pi}{h}\right)^{3/2}
                                                        \right]^{244}.
 \tag{11}
\]
The upper compact Haar density is \(1/(16\pi^2)\), and extending its
remaining integral to \(\mathbb R^3\) gives
\[
 \frac{g^3}{16\pi^2}\left(\frac{\pi^3}{h}\right)^{3/2}
 \bigg/
 \frac{g^3}{16\pi^2}\left(\frac{2\pi}{h}\right)^{3/2}
                     =\frac{\pi^3}{2\sqrt2}
 \tag{12}
\]
for each of the 244 nonforest links. All powers of \(g\) cancel
in this physical relative normalization. Every bad cell supplies its
event \(\sum_e|v_e|^2>g^2R^2\); no independence or conditional
exterior probability is used.

The positive non-on-site reference factors stay inside the exact
rough integral. Their deletion only defines the original positive
Gaussian cut matrices. The complete Majorana, original-source, and
Haar-determinant coefficient factors must be multiplied using their
own already separate envelopes; (10) does not remove any of them.

## 4. Compatibility and scope

Coalesce all primitive factors by their complete declared supports.
Each connected component carries the sum of its original quadratic
matrices and their original ranks. Two compatible components have
disjoint complete supports, so their integrated footprints and
quadratic matrices are disjoint as required by the Gaussian theorem.
New covariance connecting paths do not impose additional exclusions.

This proves the precise scalar coefficient envelope input and its
simultaneous reserve. It does not itself bound the full polymer sum or
its logarithm. That final assembly must include the actual source,
Jacobian, covariance-tail, support-conversion, and normalizing constants.
