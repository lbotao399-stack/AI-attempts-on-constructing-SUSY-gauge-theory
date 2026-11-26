# A complete Wilson word after its twenty-one curvature-pair terms

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

This is an exact local decomposition of every contractible Wilson
word. It gives the appropriate two types of classical remainder:
three curvature factors, and one curvature factor times a covariant
finite difference of curvature. All higher terms remain in their
complete ordered coefficients. No scalar cancellation between
different common graphs is assumed.

## 1. Fill the actual word and retain the whole suffix

Let \(W\) be a closed lattice word based at \(x\), of edge length
\(n\), with zero displacement on the integer cover. The complete
coordinate-sorting filling in
[three_curvature_word_remainder.md](three_curvature_word_remainder.md)
gives
\[
 W=C_1\cdots C_m,\qquad
 C_i=P_iW_{\alpha_i}(y_i)^{\varepsilon_i}P_i^{-1},
 \qquad m\le n(n-1)/2 .
 \tag{1}
\]
Here \(\alpha_i\) is one of the ordered planes
\(01,02,03,12,13,23\), and \(\varepsilon_i=1\) or \(-1\).
The fundamental plaquette \(W_{\alpha_i}(y_i)\) is positively
oriented and based at its lower corner. Converting a plaquette with
negative edge directions to this convention adds at most two edges
to its prefix, so \(|P_i|\le n+2\). Every complete filling suffix
\(C_{i+1}\cdots C_m\) remains the actual intermediate boundary word
of length at most \(n\).

For each elementary plaquette use the full traceless Hermitian
matrix
\[
 s_\alpha(y)=\frac{W_\alpha(y)-W_\alpha(y)^{-1}}{2i}.
 \tag{2}
\]
Define the transported matrix
\(T_i=\operatorname{Ad}(P_i)s_{\alpha_i}(y_i)\).
The exact SU(2) identity (5) of the cited note, now applied directly
to the matrices in (1), gives
\[
 1-\frac12\operatorname{Tr}W
  =\frac14\operatorname{Tr}
                  \left(\sum_i\varepsilon_i T_i\right)^2
      +R_3(W).
 \tag{3}
\]
The function \(R_3(W)\) is exactly its displayed radial four-chord
sum and its complete three-chord suffix sum, with the substitutions
(1)--(2). Folding one radial chord into its coefficient gives
\[
 \text{sum of three-mark coefficient envelopes of }R_3(W)
                   \le m^3\le(n+2)^6.
 \tag{4}
\]
The bound is also valid for \(m=0\), when \(W=I\) and both sides
of (3) vanish. Only complete unitary factors are folded, with the
explicit chord bound two. There is no higher-degree deletion.

## 2. Move a curvature to the word root by an exact difference

For an oriented nearest-neighbor edge \((z,\nu)\), define its full
covariant curvature difference by
\[
 \nabla_\nu^U s_\alpha(z)
       =U_\nu(z)s_\alpha(z+\widehat\nu)U_\nu(z)^{-1}
                                  -s_\alpha(z).
 \tag{5}
\]
For a negative edge use the exact expression
\[
 \nabla_{-\nu}^U s_\alpha(z)
   =-U_\nu(z-\widehat\nu)^{-1}
            \nabla_\nu^U s_\alpha(z-\widehat\nu)
                         U_\nu(z-\widehat\nu).
 \tag{6}
\]
These are functions of the original compact field, not independent
variables or a differential approximation.

If the successive vertices of \(P_i\) are
\(x=z_0,z_1,\ldots,z_{\ell_i}=y_i\), let \(P_i^{[r]}\) be its
complete prefix from \(x\) to \(z_r\). Direct telescoping gives
\[
 T_i-s_{\alpha_i}(x)
  =\sum_{r=0}^{\ell_i-1}
       \operatorname{Ad}(P_i^{[r]})
              \nabla^U_{z_{r+1}-z_r}s_{\alpha_i}(z_r).
 \tag{7}
\]
There are at most \(n+2\) terms, each containing one full difference
(5) or (6), with its complete path coefficient.

Set \(S_i=s_{\alpha_i}(x)\). For each ordered pair the exact identity
\[
 \operatorname{Tr}(T_iT_j-S_iS_j)
       =\operatorname{Tr}[(T_i-S_i)T_j]
                    +\operatorname{Tr}[S_i(T_j-S_j)]
 \tag{8}
\]
keeps every nonlinear term. Using (7) and
\(|\operatorname{Tr}(AB)|\le2\|A\|_{\rm op}\|B\|_{\rm op}\),
the difference between the quadratic expression in (3) and
\(\operatorname{Tr}(\sum_i\varepsilon_iS_i)^2/4\)
has a representation with one curvature and one covariant curvature
difference, of coefficient envelope at most \(m^2(n+2)\).

## 3. Match the complete clover representatives

Use precisely the anti-Hermitian clover field of the accepted
extraction,
\[
 F_{\mu\nu}(x)=\frac18
       \sum_{p\in{\rm clover}_{\mu\nu}(x)}(U_p-U_p^{-1}).
 \tag{9}
\]
Its four based paths are
\[
 (\mu,\nu,-\mu,-\nu),\quad
 (\nu,-\mu,-\nu,\mu),\quad
 (-\mu,-\nu,\mu,\nu),\quad
 (-\nu,\mu,\nu,-\mu).
 \tag{10}
\]
For a fixed plane, these are the positive elementary plaquettes at
\(x\), \(x-\widehat\mu\),
\(x-\widehat\mu-\widehat\nu\), \(x-\widehat\nu\), transported to \(x\)
by paths of lengths zero, one, two, and one. Consequently
\[
 -iF_\alpha(x)=\frac14
   \sum_{p\in{\rm clover}_\alpha(x)}
             \operatorname{Ad}(P_p)s_\alpha(y_p).
 \tag{11}
\]
Applying (7) to these four paths shows that
\(-iF_\alpha(x)-s_\alpha(x)\) is an exact sum of covariant curvature
differences with total coefficient envelope at most
\((0+1+2+1)/4=1\).

Define the actual integer oriented area of the word in plane \(\alpha\)
by
\[
                    A_\alpha(W)=
                          \sum_{i:\alpha_i=\alpha}\varepsilon_i.
 \tag{12}
\]
This is also the signed area of the projected lattice polygon:
for \(\alpha=(\mu,\nu)\), it equals
\(\sum_{\text{edges of }W} z_\mu\,\Delta z_\nu\), where \(z\)
is the edge's starting vertex relative to \(x\). Sorting to the
trivial word changes that area by exactly each signed elementary
plaquette in (1), which proves this equality.

Combining (3), (7)--(12) gives the complete local identity
\[
 \boxed{\quad
 1-\frac12\operatorname{Tr}W
 =-\frac14\operatorname{Tr}
          \left(\sum_{\alpha\in\{01,02,03,12,13,23\}}
                         A_\alpha(W)F_\alpha(x)\right)^2
       +R_3(W)+R_{\nabla}(W).
 \quad}
 \tag{13}
\]
Every term in \(R_\nabla(W)\) has one full curvature factor and one
full covariant difference (5), with all its transported coefficients.
The exact pair identities (8) are used first for the paths \(P_i\),
then for (11). Their complete coefficient envelope is at most
\[
                 m^2(n+2)+m^2\le(n+2)^5.
 \tag{14}
\]

The twenty-one local coefficients in (13) are therefore exactly
\[
 \begin{cases}
  -A_\alpha(W)^2/4,
            &\text{multiplying }\operatorname{Tr}(F_\alpha^2),\\
  -A_\alpha(W)A_\beta(W)/2,
            &\text{multiplying }\operatorname{Tr}(F_\alpha F_\beta),
                        \quad\alpha<\beta .
 \end{cases}
 \tag{15}
\]
All three complementary-plane pairs are present. The orientation-odd
combination is not inferred from the summed quadratic Hessian.

## 4. Full support and coefficient costs

Each marked plaquette, each difference (5), every inverse edge,
and every coefficient path is kept. An individual term of
\(R_3(W)\) or \(R_\nabla(W)\) has a connected complete word support
of length at most
\[
                              16(n+2).
 \tag{16}
\]
For a three-mark term, the three prefixes cost at most \(6(n+2)\),
the complete filling suffix costs at most \(n\), and the three
marked plaquettes cost twelve. The radial terms and the folded
fourth chord fit the same larger bound. For a difference term,
the two complete prefixes cost at most \(4(n+2)\); its two adjacent
plaquettes, the connecting edge, and the other full curvature fit
the remaining budget. The clover replacement uses paths of length
at most two and its four coefficients have total magnitude one.

At independent relative-link Pauli radius \(\rho\), the unmarked
coefficient words have absolute majorant at most
\(e^{24\rho(n+2)}\). At support exponent \(a\), (4), (14) and (16)
give, for one original word,
\[
 \text{complete coefficient envelope of both remainder families}
 \le2(n+2)^6e^{(16a+24\rho)(n+2)} .
 \tag{17}
\]
The matrix trace and all adjoint transports remain exact. The
Hermitian/anti-Hermitian descriptions specify real compact values;
all complex coefficients are continued by the complete inverse-word
expressions.

For a translated family with original numerical word coefficients
\(c_W\), the supports in (16) can contain a specified root in at
most \(16(n+2)\) translations. Thus the simultaneous complete rooted
bound is
\[
 \boxed{\quad
 32\sum_W|c_W|(n_W+2)^7
             e^{(16a+24\rho)(n_W+2)} .
 \quad}
 \tag{18}
\]
If the incoming complete word budget has exponent
\(d>16a+24\rho\), its exact sufficient constant is
\[
 \frac{32\cdot7!}{(d-16a-24\rho)^7}
              \sum_W |c_W|e^{d(n_W+2)}.
 \tag{19}
\]
This follows term by term from the seventh term of the positive
exponential series. It is independent of the volume and has no
exponential of the filling area.

## 5. What this proves for a scalar reference class

For an actual exponentially summable contractible Wilson-word
expansion, (13) is an exact decomposition into all twenty-one
specified clover pairs and two complete remainder families. The
local coefficients of the translated action are the original word
sums of (15). Vanishing of those complete constant-curvature jets
therefore removes precisely the displayed local pair sum.

The finite-cutoff coefficient probes used elsewhere in C13 are a
different bounded matching prescription. Their vanishing is not
silently identified with the vanishing of the word sums (15);
any difference of the two local prescriptions remains an explicit
twenty-one-term add-and-subtract identity. A winding word with
nonzero cover displacement is kept whole and is not covered by (1).

The complete linear mean sends the first remainder family with
the cubic gain already proved in
[grouped_free_curvature_mean.md](grouped_free_curvature_mean.md).
For the second family one also needs the actual fine covariant
difference of that mean, including its nonlinear curvature error.
The nonlinear stationary composition, its actual generated word or
marked-coefficient budget, and the global rough-history comparison
remain separate C15 requirements.

In particular no \(g^{-2}\) remainder from (13) is declared small
in an unchanged unweighted GOOD interaction norm. Its full classical
value belongs in an admitted classical reference or in a separately
proved energy-weighted component.
