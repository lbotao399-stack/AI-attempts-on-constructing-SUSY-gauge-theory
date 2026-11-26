# Exact covariant lifting of a linear curvature identity

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This lemma is the local algebra needed to compare the nonlinear
stationary curvature with the small grouped free curvature map.
It concerns identities linear in curvature, with their actual
output-rooted supports. It does not infer a globally local cubic
scalar remainder from a matching summed Hessian.

All paths and cells below are on the integer cover. On a periodic
lattice their complete images, including every winding, are retained.
Only cover-closed words are filled.

## 1. A fully specified cubical contraction

An oriented \(p\)-cell is written \([x;I]\), where \(x\in\mathbb Z^4\)
is its lower corner and \(I\) is an increasing list of \(p\) coordinate
axes. The list is empty for a vertex. Its boundary is the finite
signed sum
\[
 \partial[x;I]=
 \sum_{r=1}^{p}(-1)^{r-1}
 \left([x+\widehat I_r;I\setminus I_r]
                         -[x;I\setminus I_r]\right).
 \tag{1}
\]
No group variables enter this combinatorial identity.

The coordinate-order path from zero to \(x\) is the sum of edges
that first change coordinate one, then two, then three, then four.
For the following definition, a signed interval sum from zero to an
integer \(x_i\) means
\[
 \sum_{t:0\to x_i}a_t=
 \begin{cases}
 \sum_{t=0}^{x_i-1}a_t,&x_i>0,\\
 -\sum_{t=x_i}^{-1}a_t,&x_i<0,\\
 0,&x_i=0 .
 \end{cases}
 \tag{2}
\]
For \(i>\max I\), with \(\max\varnothing=0\), let \(x^{(i,t)}\)
have coordinates \(x_j\) for \(j<i\), coordinate \(t\) at \(i\),
and zero for \(j>i\). Define the prism operator on every basis cell by
\[
 h_p[x;I]=(-1)^p\sum_{i>\max I}
              \sum_{t:0\to x_i}[x^{(i,t)};I\cup\{i\}].
 \tag{3}
\]
In particular \(h_0[x;\varnothing]\) is exactly the path just described.

The boundary terms at each interval endpoint telescope. Terms from
the earlier axes cancel between the two sides, giving
\[
 \partial h_p+h_{p-1}\partial=I\quad(p\ge1),\qquad
 \partial h_0[x;\varnothing]=[x;\varnothing]-[0;\varnothing].
 \tag{4}
\]
The direct endpoint telescoping includes every signed cell in
(3) and gives (4) without a limiting argument.

The number of prism cells in (3), counted with coefficient magnitude,
is at most \(|x|_1\), and every resulting cell base has distance at
most \(|x|_1\) from zero. For a finite two-chain \(K\), (4) states
the exact decomposition
\[
                     K-h_1\partial K=\partial h_2K.
 \tag{5}
\]
The same identity holds for exponentially summable chains, since
one additional first distance moment sums every prism absolutely.

## 2. The exact six-face group identity

Write the complete positive plaquette based at \(x\) as
\(W_{ij}(x)\), with \(i<j\), and use the original fundamental links
\(U_i(x)\). For \(i<j<k\), the two three-swap routes taking the
ordered path \(ijk\) to \(kji\) give
\[
\begin{split}
 &W_{ij}(x)\,
 U_j(x)W_{ik}(x+\widehat j)U_j(x)^{-1}\,
 W_{jk}(x)\\
 &\quad=
 U_i(x)W_{jk}(x+\widehat i)U_i(x)^{-1}\,
 W_{ik}(x)\,
 U_k(x)W_{ij}(x+\widehat k)U_k(x)^{-1}.
\end{split}
 \tag{6}
\]
For each swap the old open path times the inverse new path is the
actual based elementary plaquette. Their products telescope, so (6)
is an identity of the full noncommuting matrices.

Let \(C_1,\ldots,C_6\) be the three left factors in (6), followed
by the inverse of the three right factors in reverse order.
Their complete product is the identity. Expansion only until the
second selected nonidentity factor gives
\[
 \sum_{\ell=1}^6(C_\ell-I)
 =-\sum_{\ell<m}(C_\ell-I)(C_m-I)
                          C_{m+1}\cdots C_6 .
 \tag{7}
\]
Thus its linear face sum has an exact representation with fifteen
terms, each containing two explicit elementary curvature chords.
Every term after its second mark remains in the complete suffix.
The signed face sum of (6)--(7) is the negative of the oriented
cube boundary in (1). Multiplying the complete identity by minus one
therefore gives the boundary convention used in (11)--(12); its
coefficient envelope is unchanged.

For real compact fields define the traceless Hermitian curvature
matrix
\[
                    s_{ij}(x)=
                         \frac{W_{ij}(x)-W_{ij}(x)^{-1}}{2i}.
 \tag{8}
\]
Taking the anti-Hermitian part of (7), divided by \(i\), converts
the left side into the corresponding signed sum of the six
transported matrices (8). If every plaquette chord has operator
norm at most \(\delta\), the right side has norm at most
\(15\delta^2\). Each anti-Hermitian part is written as its two
complete ordered terms, each with coefficient magnitude one half.
For complex coordinates, those two inverse-word expressions give
the holomorphic continuation; complex conjugation is not applied
to a coordinate.

## 3. Put all faces in one fixed output-root frame

Let \(\tau_y\) be the actual coordinate-order transport from zero
to \(y\). Associate to an oriented two-cell the matrix
\[
                 \operatorname{Ad}(\tau_y)s_{ij}(y)
                         =\tau_y s_{ij}(y)\tau_y^{-1}.
 \tag{9}
\]
The exact six-face identity (6) instead transports faces by the
cube-root path and at most one additional cube edge. For a cube
based at \(x\), compare each of those paths with its path in (9).
Their closed difference has length at most \(2(|x|_1+1)\).
Sorting its coordinate steps fills it by at most
\(2(|x|_1+1)^2\) elementary plaquettes.

Use the complete first-order filling identity from
[three_curvature_word_remainder.md](three_curvature_word_remainder.md),
equation (12). In the difference of two conjugations,
\[
 A s A^{-1}-B s B^{-1}
        =(A-B)sA^{-1}+Bs(A^{-1}-B^{-1}),
 \tag{10}
\]
this filling supplies one curvature chord and the displayed \(s\)
supplies the second. Both unmarked coefficients are complete
unitary words on real compact fields. The bound for one face is
therefore \(4(|x|_1+1)^2\delta^2\). Summing six faces and (7)
gives the conservative bound
\[
 \left\|\sum_{\text{oriented faces of the cube}}
                  \operatorname{Ad}(\tau_y)s_{ij}(y)\right\|
             \le64(|x|_1+2)^2\delta^2.
 \tag{11}
\]
More precisely, the entire left side has an exact two-curvature
representation whose coefficient envelope is the constant in (11).
This stronger statement follows from (7), (10), and the finite
filling sums before taking a norm.

Every individual coefficient, both marked plaquettes, and the output
root have connected support with complete word length at most
\(64(|x|_1+3)\). For the comparison terms, a filled loop of length
\(n\le2(|x|_1+1)\) contributes at most \(3n\) unmarked transport
edges, its marked plaquette, and the two outer root paths plus the
other marked plaquette. Their total is less than the stated bound.
For (7), the local six-face word costs at most thirty-six edges,
and the outer root transports cost \(2|x|_1\), also below it.
No individual support is charged the area of the complete filling.

## 4. The full two-curvature error in a linear identity

For a two-chain \(K\), let \(K_{y,ij}\) denote its scalar coefficient
at the oriented plaquette \([y;ij]\). Combining (5) and (11) proves
the exact identity
\[
\begin{split}
 &\sum_{y,i<j}K_{y,ij}\operatorname{Ad}(\tau_y)s_{ij}(y)\\
 &\quad-
 \sum_{y,i<j}(h_1\partial K)_{y,ij}
                  \operatorname{Ad}(\tau_y)s_{ij}(y)\\
 &=\sum_{x,i<j<k}(h_2K)_{x,ijk}
   \big\{\operatorname{Ad}(\tau_{x+\widehat i})s_{jk}(x+\widehat i)
           -\operatorname{Ad}(\tau_x)s_{jk}(x)\\
 &\hspace{30mm}
       -\operatorname{Ad}(\tau_{x+\widehat j})s_{ik}(x+\widehat j)
           +\operatorname{Ad}(\tau_x)s_{ik}(x)\\
 &\hspace{30mm}
       +\operatorname{Ad}(\tau_{x+\widehat k})s_{ij}(x+\widehat k)
           -\operatorname{Ad}(\tau_x)s_{ij}(x)\big\}.
\end{split}
 \tag{12}
\]
The right side is specified by the finite sums (3), (7), (10) and
the elementary sorting of each comparison path. It contains every
original term and is not a Taylor truncation.

Its real coefficient envelope is bounded by
\[
                    64\sum_{y,i<j}
                        |K_{y,ij}|(|y|_1+3)^3 .
 \tag{13}
\]
At independent relative-link Pauli coordinate radius \(\rho\), a
coefficient word of length \(n\) has complete absolute majorant
\(e^{3\rho n/2}\). At connected-support exponent \(a\), the
coefficient envelope, with the two marked curvature factors still
explicit, is consequently at most
\[
 64\sum_{y,i<j}|K_{y,ij}|(|y|_1+3)^3
       e^{(64a+96\rho)(|y|_1+3)} .
 \tag{14}
\]
For the translated family rooted at an arbitrary lattice site, the
support can contain that site in at most \(64(|y|_1+3)\) translations.
A simultaneous rooted bound is therefore
\[
 \boxed{\quad
 4096\sum_{y,i<j}|K_{y,ij}|(|y|_1+3)^4
       e^{(64a+96\rho)(|y|_1+3)} .
 \quad}
 \tag{15}
\]
All coefficients are bounded individually before any integration.
An initial exponential chain budget at a strictly larger exponent
pays this fourth moment explicitly: for
\(d>64a+96\rho\),
\[
 (|y|_1+3)^4 e^{-d(|y|_1+3)}
 \le\frac{4!}{(d-64a-96\rho)^4}
                      e^{-(64a+96\rho)(|y|_1+3)}.
 \tag{16}
\]
This is the fourth term of the positive exponential series.
The estimates are independent of volume.

## 5. Application to the grouped mean, and its exact limitation

Suppose two output-rooted exponentially local plaquette formulas
have the same free link-current map. Their difference \(K\) has
\(\partial K=0\). Equation (12) then expresses their complete
covariant difference with two actual curvature factors, bounded by
(15). This is precisely what is needed when replacing the raw
staircase-minus-inverse-force formula by the small canonical
curvature map in
[grouped_free_curvature_mean.md](grouped_free_curvature_mean.md).
Multiplication of the covariant kernels adds the separately bounded
path-composition errors; each such error also contains one curvature
chord and multiplies the existing curvature factor.

The stationary equation still needs its actual full-history Hessian
inverse, the complete nonlinear force, and their common analytic
radius. These are additional inputs. Equation (12) does not estimate
a probability, physical normalization, a full scalar output, or a
next-step interaction. A zero scalar Hessian is a quadratic rather
than a linear curvature identity and is not covered by this lemma.
