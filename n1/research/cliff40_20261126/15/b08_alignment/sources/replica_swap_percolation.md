# An exact replica-swap bound using annealed simultaneous defect tails

24 November 2026. Author: GPT-6 Astra Pro, response-pair research agent.
Human operator: Li Botao. [Task 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).

This is a proved abstract finite-volume lemma. Its application to the actual
averaged Wilson law requires the separately displayed input estimates below;
the lemma does not convert an unstructured marginal tail into mixing.
The distinguishing extra input is a product reference and a complete local
interaction whose oscillation is small when its own variables are good.

## 1. Exact law, including hard factors

Let the sites be the complete set of integrated nonforest links, with their
three real coordinates grouped together. The argument also permits extra
independent compact Haar variables. Give the sites a graph distance.
Suppose a probability density has the exact representation

\[
 d\mu(\phi)=Z^{-1}\prod_i d\gamma_i(\phi_i)
                         \prod_X b_X(\phi_X),\qquad b_X\ge0.             \tag{1}
\]

The reference is a product. Supports are finite subsets, including singleton
supports; they need not be nearest-neighbor sets. Hard local constraints are
allowed by setting a factor to zero. Countably many strictly positive factors
are allowed when their logarithms converge uniformly absolutely, apart from
finitely many explicitly retained hard factors. Assume \(0<Z<\infty\).
No normalization of a restricted good region occurs in (1).

Take two independent samples \(\phi,\psi\). A swap at a site interchanges
their values there. For one support put

\[
 w_X=b_X(\phi_X)b_X(\psi_X),\qquad
 m_X=\min_{\text{all }2^{|X|}\text{ site swaps}}w_X,
 \qquad w_X=m_X+(w_X-m_X).                                  \tag{2}
\]

Expand the last sum with a closed/open label for each support. This defines
an exact positive joint measure extending \(\mu\otimes\mu\). Conditional
on the two fields, labels are independent, with

\[
 \mathbb P(X\text{ open}\mid\phi,\psi)=1-m_X/w_X.             \tag{3}
\]

The formula is used only where the doubled density is positive. If a hybrid
configuration violates a hard constraint, \(m_X=0\), and that support is
open with probability one. Thus a hard compact domain is retained exactly.

For \(b_X=e^{-\Phi_X}\), a bound \(|\Phi_X|\le v_X\) on every hybrid
configuration implies

\[
 0\le\mathbb P(X\text{ open}\mid\phi,\psi)
          \le1-e^{-4v_X}\le4v_X.                            \tag{4}
\]

Subtracting any field-independent constant from \(\Phi_X\) leaves (3)
unchanged. For a globally bounded long interaction the same estimate applies
without any good-field restriction.

## 2. Component swaps and a covariance identity

Join all sites of every open support into a hypergraph. A closed factor
\(m_X\) is invariant under every individual site swap. An open factor
\(w_X-m_X\) is invariant under simultaneous exchange of both replicas on
its entire support. Consequently, conditional on unordered site pairs,
open supports, and internal orientations modulo component exchange,
the exchanges of distinct connected components are independent fair signs.
The product reference in (1) is invariant under the same exchanges.

For complex observables use the bilinear covariance, with no conjugation.
If changing the value at site \(i\) between \(\phi_i\) and \(\psi_i\),
at any hybrid configuration, changes \(f\) by at most \(d_i(f)\), then
the oscillation under exchange of a component is at most
\(\sum_{i\text{ in component}}d_i(f)\). The resulting exact estimate is

\[
 \boxed{\left|\operatorname{Cov}_\mu(f,h)\right|
 \le\frac12\sum_{i,j}\mathbb E\!\left[
       d_i(f)d_j(h)\mathbf1_{i\leftrightarrow j}\right].}     \tag{5}
\]

Here the expectation includes the exact two-replica law and its labels.
To verify the constant, use
\(\operatorname{Cov}(f,h)=\tfrac12\mathbb E[(f(\phi)-f(\psi))
(h(\phi)-h(\psi))]\). Expand each conditional function of component
signs in its Walsh basis. The difference from global exchange retains
precisely the odd subsets, with coefficient two. Cauchy--Schwarz, assigning
each nonempty subset to any one of its members (or overcounting all members),
and Parseval give

\[
 2\sum_{S\text{ odd}}|\widehat f(S)\widehat h(S)|
 \le2\sum_C\left(\sum_{S\ni C}|\widehat f(S)|^2\right)^{1/2}
                 \left(\sum_{S\ni C}|\widehat h(S)|^2\right)^{1/2}
 \le\frac12\sum_C\operatorname{osc}_C(f)\operatorname{osc}_C(h).
\]

This proof applies to complex values as written. It never requires replacing
the bilinear covariance by a positive scalar contraction.

## 3. Good supports, bad balls, and globally small tails

Call a site bad when either replica has \(|\phi_i|>r\). Assume the actual
one-replica law obeys, for every specified set \(K\),

\[
 \mu(|\phi_i|>r\text{ for every }i\in K)\le p^{|K|}.           \tag{6}
\]

Independence of the replicas and a union over their assignments imply
\(\mathbb P(K\text{ all bad})\le(2p)^{|K|}\).
No conditioning on exterior field values is made in this assertion.

Split the interaction supports into short and long supports. Each short
support containing \(i\) lies in a fixed finite neighborhood of \(i\).
Choose a ball \(S_i\) containing the union of every such support. On a short
support with no bad site, assume (4) with the bound \(v_X\). On long supports
assume a global bound \(v_X\). Put \(q_X=\min\{1,4v_X\}\).

Use independent uniforms for the labels in (3). The actual open graph is
contained in the union of:

- the whole ball \(S_i\) for every bad site \(i\);
- independent supports \(X\) present with probability \(q_X\).

The uniforms are independent of the fields. Therefore any specified distinct
bad-ball centers and distinct independent supports occur together with
probability at most

\[
 (2p)^{\text{number of bad-ball centers}}\prod_X q_X.          \tag{7}
\]

This is the step that uses a simultaneous marginal tail correctly. It does
not assert that the defect set is independent, and does not require a
conditional bad probability bounded by \(p\).

## 4. Explicit weighted connectivity criterion

Assign weight \(2p\) to each labeled bad ball \(S_i\), and weight \(q_X\)
to each independent support. Distinct labels with the same support are
kept distinct. Write these weights as \(w_X\). If, for some \(\kappa>0\),

\[
 \boxed{\mathcal S_\kappa=
  \sup_i\sum_{X\ni i}w_X(|X|-1)e^{\kappa\operatorname{diam}X}<1,} \tag{8}
\]

then the actual open graph satisfies

\[
 \boxed{\sum_j e^{\kappa\operatorname{dist}(i,j)}
                   \mathbb P(i\leftrightarrow j)
                   \le\frac1{1-\mathcal S_\kappa}.}          \tag{9}
\]

Proof: a connection has a simple hyperedge path, with no repeated support
label. For each such path, (7) bounds its probability by the product of its
weights. Sum over the next site in each hyperedge. Its contribution to the
weighted row sum is at most (8), by the triangle inequality for distance.
Summing over path length gives the geometric series in (9). Extending the
sum to paths with repeated labels only adds positive terms; the product
bound is needed only for the original simple paths.

If balls have at most \(N\) sites, diameter at most \(D\), and at most
\(N\) labeled balls contain a fixed site, their entire contribution to (8)
is bounded by

\[
                         2p\,N(N-1)e^{\kappa D}.             \tag{10}
\]

All constants in (5)--(10) are independent of the number of sites.

## 5. Transferring simultaneous moments through a complete linear change

The following lemma supplies (6) after approximate whitening without
factorizing the transformed compact domain. Suppose the actual law of
three-vector link variables \(u_i\) satisfies

\[
 \mathbb E\exp\!\left[t_0\sum_{i\in K}|u_i|^2\right]
          \le B^{|K|}\quad\text{for every }K,\qquad B\ge1.   \tag{11}
\]

Let \(\phi=R u\), where the full block row and column sums of the matrix
\(R\) are at most \(A\). Then

\[
 \boxed{\mathbb E\exp\!\left[\frac{t_0}{A^2}
                          \sum_{i\in K}|\phi_i|^2\right]
                \le B^{|K|},\qquad
        p=B e^{-t_0r^2/A^2}.}                              \tag{12}
\]

Indeed Cauchy--Schwarz gives
\(\sum_{i\in K}|\phi_i|^2\le A\sum_j w_j|u_j|^2\), where
\(w_j=\sum_{i\in K}\|R_{ij}\|\le A\) and
\(\sum_jw_j\le A|K|\). Put \(\lambda_j=w_j/A\).
The layer-cake identity expresses \(\sum_j\lambda_j|u_j|^2\) as
\(\int_0^1\sum_{j:\lambda_j\ge s}|u_j|^2ds\).
Generalized Hölder applied to these nested sets and (11) bounds its
exponential moment by \(B^{\sum_j\lambda_j}\le B^{|K|}\).
Exponential Markov inequality gives the last assertion of (12).
Finite-dimensional approximation proves the same statement for summable
infinite rows if needed. In a finite torus all sums are already finite.

## 6. A quantitative smooth-observable covariance

Put \(t=t_0/A^2\). Suppose observables defined on every hybrid configuration
have deterministic directional derivative bounds
\(\|\partial_i f\|\le g b_i(f)\) and
\(\|\partial_i h\|\le g b_i(h)\). Then
\(d_i(f)\le g b_i(f)|\phi_i-\psi_i|\).
Equation (12) gives
\(\mathbb E|\phi_i|^4\le2B/t^2\) and
\(\mathbb E|\phi_i-\psi_i|^4\le32B/t^2\).
Apply Cauchy--Schwarz to (5), then (9), to obtain

\[
 \boxed{|\operatorname{Cov}_\mu(f,h)|
 \le\frac{g^2\sqrt{32B}}{2t\sqrt{1-\mathcal S_\kappa}}
 \sum_{i,j} b_i(f)b_j(h)
                     e^{-\kappa\operatorname{dist}(i,j)/2}.} \tag{13}
\]

This is the required type of separated response-pair estimate, conditional
on the explicitly checkable representation, moments, and smallness inputs
(1), (4), (6), and (8). The gauge application must establish all of those
inputs for its actual compact law. An abstract tail statement alone would
not supply the small-interaction representation (1), (4).

Extra independent Haar coordinates may be retained in the same product
reference. Their component exchanges are covered by (5). For observables
depending on such coordinates, their exact bounded oscillations supply
additional singleton overlap terms; they cannot be discarded or moved
through an orbit-dependent source factor.
