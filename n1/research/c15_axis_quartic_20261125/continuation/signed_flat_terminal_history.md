# Signed conditional normalization on a flat terminal gauge background

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Date: 2026-11-24 (America/Los_Angeles). Issue #68; Wilson–Majorana
C14/C15 interface. This is a bounded reference theorem. Independent AI
review is required.

## 1. The actual conditional reference

Use the full histories, scalar action and exact normalized kernels of
[grouped_history_complement.md](grouped_history_complement.md). The group
has fixed length \(k\), and its fixed starting torus has \(V_0\) sites and
temporal period \(N_0\). The starting free-family depth \(j\) is arbitrary.
The complete starting Majorana matrix is exactly
\(D_j^{\rm cov}(U_0)+mI\), with its original oriented Pfaffian and thermal
spin sign. Intermediate Majorana kernels, when inserted, integrate to
one coefficientwise; all physical sources remain in the complete
polynomial after that integration.

Fix a **flat** terminal compact gauge field \(U_k\). Its temporal
holonomy must lie within fundamental quaternion angle \(\pi/4\) of a
center. The spatial holonomies are arbitrary commuting holonomies
compatible with flatness. This is a theorem at that specified terminal
argument, not a restriction of the original gauge integral.

The nested staircase \(E^k(U_k)\) is flat and has exactly the same
four global holonomies. Use the full constants from the PR82
[terminal-reference proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/sources/terminal_reference_normalization.md),
now on the starting torus:
\[
 |m|\le\frac1{54N_0^2},\qquad n=6V_0,\qquad
 M=9+4S_0(e^{-\sigma}),\qquad
 \sigma=(2^{21}\pi^2)^{-1},\qquad
 p_{\rm flat}=(54N_0^2)^{-n}.                                  \tag{1}
\]
Here \(S_0(q)=\sum_{r\in\mathbb Z^4}q^{|r|_1}\) and
\(S_1(q)=\sum_{r\in\mathbb Z^4}|r|_1q^{|r|_1}\), exactly the existing
lattice sums. Every sum includes all integer-cover paths before
periodization. In particular \(\|D_j^{\rm cov}+m\|\le M\) for all
compact fields and every \(j\).

At the flat staircase, all thermal momentum-color blocks have
\(|p_0|\ge\pi/(2N_0)\). The source's complete repeated-free lower
bound and original Wilson specialization therefore give
\[
 \operatorname{Re}[D_j^{\rm cov}(E^k(U_k))+mI]
             \ge(54N_0^2)^{-1}I,\qquad
 \frac{\operatorname{Pf}[C(D_j^{\rm cov}(E^k(U_k))+mI)]}
      {\operatorname{Pf}C}\ge p_{\rm flat}.                    \tag{2}
\]
The oriented flat Pfaffian is nonnegative by the exact polynomial
identity in that source, for all momentum and color labels. The
positive lower bound in (2) uses its additional temporal-holonomy
condition. No singular fiber elsewhere is excluded.

## 2. Full fine-field distance from the flat staircase

Use the existing nested-forest result in
[variational_constant_curvature.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/gauge_running/variational_constant_curvature.md),
section “Interior coercivity through all preceding layers.”
Combine its explicitly sufficient constant with the new all-level
bound (7a) of the preceding note, contributed by the separate reviewer
quartic_full_space_review. With \(C=204111709788672\), one may use
\[
 C_k=\min\{3408\cdot48k\,2706^{k-1}+54,\ 1704kC\}.              \tag{3}
\]
For flat terminal field its comparison action is the full classical
history action. The actual normalized kernel potential is at least
the classical transition cost, and \(S_j^+\ge cS_W\).
If \(E\) denotes the exact full scalar history energy in equation (2)
of the preceding note, that result gives
\[
 \sum_{i=0}^{k-1}\sum_{e\ {\rm nonforest}}
     \|I-e^{iw_{i,e}\cdot\sigma/2}\|^2
                      \le\frac{C_k}{c}E.                    \tag{4}
\]
These are independent full compact relative-link coordinates,
with the original gauge-orbit Haar integrals retained.

There is one compatible fine gauge frame in which an individual fine
link is either identity or the ordered product of at most one relative
link from each of the \(k\) ancestor levels, followed by its prescribed
flat staircase link. This follows inductively from the actual staircase:
an interior link is identity; a boundary link is one parent link.
The residual factor multiplies that link at its endpoint. Higher
forest frame changes conjugate those factors by unitary matrices.
Thus telescoping and the ordinary Cauchy–Schwarz inequality give
\[
 \sup_e\|U'_{0,e}-E^k(U_k)_e\|
 \le\sum_{i=0}^{k-1}\sup_e
       \|I-e^{iw_{i,e}\cdot\sigma/2}\|
 \le\sqrt{\frac{kC_k}{c}}\,E^{1/2}.                            \tag{5}
\]
The second choice in (3) gives the explicit weaker but simpler bound
\(k\sqrt{1704C/c}\,E^{1/2}\). In particular this comparison need not
pay the old exponential \(2706^{(k-1)/2}\).
This is a coordinate comparison in the full fiber. It does not discard
a holonomy or a fermionic coordinate.

Each path in the exact covariant free matrix has its original
integer-cover length \(|r|_1\) and coefficient norm at most
\(4e^{-\sigma|r|_1}\). The adjoint difference of two SU(2) links
is at most twice their fundamental chord. Telescoping each full
transport and summing the complete row and column bounds proves
\[
 \|D_j^{\rm cov}(U_0')-D_j^{\rm cov}(E^k(U_k))\|
 \le8S_1(e^{-\sigma})\sqrt{\frac{kC_k}{c}}\,E^{1/2}.            \tag{6}
\]
All twenty-four ordered paths, all aliases already present in their
coefficients, and all winding labels remain. Gauge covariance identifies
the Pfaffian of \(U_0'\) with that of the original \(U_0\).

The complete Pfaffian cofactor inequality, valid through zeros, is
\[
 |\operatorname{Pf}A-\operatorname{Pf}B|
       \le nM^{n-1}\|A-B\|.
\]
The charge matrix is unitary and its Pfaffian has modulus one in the
fixed canonical normalization. Hence the difference of the actual
oriented reference Pfaffian and its flat value is bounded by
\[
 8nM^{n-1}S_1(e^{-\sigma})
           \sqrt{\frac{kC_k}{c}}\,E^{1/2}.                    \tag{7}
\]

## 3. A normalized moment of the full history energy

Let \(\mathbb P_g(\cdot\mid U_k)\) be the **positive scalar**
conditional measure in the preceding note. At a flat terminal field,
its denominator lower bound has no term divided by \(g^2\).
Use its exact constants
\[
 \begin{split}
 K_{\rm cond}
 &=96C_{\rm gauge}V_0+10(V_0-V_k)
       +\frac{81(V_0-V_k)}{20}\log(3\pi^3),\\
 D_{\rm cond}&=\frac{243(V_0-V_k)}{20}.
 \end{split}                                                  \tag{8}
\]
The numerator of an energy tail has Haar measure at most one.
Every factor \(K_0(g)\) cancels. Consequently, for any \(u\ge0\),
\[
 \mathbb P_g(E>u\mid U_k)
       \le e^{K_{\rm cond}}g^{-D_{\rm cond}}e^{-u/g^2}.         \tag{9}
\]
Also, pointwise on the complete compact domain,
\[
             0\le E\le48C_{\rm gauge}V_0+\frac25(V_0-V_k).
                                                                    \tag{10}
\]
There are \(6V_0\) original plaquettes of Wilson energy at most eight.
Each kernel potential is at most eight, and its exact edge count is
\((V_0-V_k)/20\). These facts prove (10).

For
\[
 0<g\le\min\left\{1,\frac1{4(K_{\rm cond}+D_{\rm cond})^2}\right\},
                                                                    \tag{11}
\]
the elementary logarithm bound from the preceding note gives
\[
 K_{\rm cond}+D_{\rm cond}\log(1/g)\le\frac1{2g}.
\]
Equation (9) at \(u=g\) therefore gives
\[
             \mathbb P_g(E>g\mid U_k)
                   \le e^{-1/(2g)}\le2g.                    \tag{12}
\]
Split the expectation at \(E=g\), using the full maximum (10) on
the remaining event. This proves the explicit normalized moment
\[
 \boxed{
 \mathbb E_g(E^{1/2}\mid U_k)
 \le\left[1+2\sqrt{48C_{\rm gauge}V_0+\frac25(V_0-V_k)}\right]\sqrt g.
 }                                                            \tag{13}
\]
No probability is inferred from a deterministic energy without its
normalizer: (8)–(12) retain that normalization explicitly.

## 4. A strictly positive signed conditional reference

Combining (7) with (13) bounds the **mean absolute difference**
from the constant flat Pfaffian. Impose, in addition to (11), the
explicit positive coupling condition
\[
 g\le
 \frac{c\,p_{\rm flat}^2}
 {256n^2M^{2n-2}S_1(e^{-\sigma})^2 kC_k
 \left[1+2\sqrt{48C_{\rm gauge}V_0+\frac25(V_0-V_k)}\right]^2}.
                                                                    \tag{14}
\]
Then that mean absolute difference is at most \(p_{\rm flat}/2\).

Write \(Z_{\rm gauge}(U_k)\) for the complete scalar conditional
integral and \(Z_{\rm ref}(U_k)\) for the same integral with the full
starting Majorana Gaussian integrated in its original orientation.
Write \(Z_{\rm abs,ref}(U_k)\) for that same integral with the
absolute value of its entire oriented Pfaffian. These are integrals
over every intermediate compact field, with the terminal argument
fixed. Equations (2), (7), (13), (14) give
\[
 \boxed{
 Z_{\rm ref}(U_k)\ge\frac{p_{\rm flat}}2 Z_{\rm gauge}(U_k)>0,
 \qquad
 \frac{Z_{\rm abs,ref}(U_k)}{Z_{\rm ref}(U_k)}\le3.
 }                                                            \tag{15}
\]
Indeed, if the actual constant flat value is \(a\ge p_{\rm flat}\)
and the integrated absolute error is \(\delta\le p_{\rm flat}/2\),
the two bounds use \(a-\delta\) and \((a+\delta)/(a-\delta)\).
The latter is at most three. Neither \(a\) nor the entire rough
contribution is silently replaced by its lower bound.

This result is uniform in the free-family depth \(j\) at the specified
fixed group and torus. It is not a uniform-volume estimate, nor a
claim that all real coarse gauge backgrounds obey (15).

## 5. Complete source coefficients and the actual bad-history remainder

Set the exterior row radius to \(h=M^{-1/2}\). For the full history
polynomial \(P\) in the preceding note, with compact norm at most
\(B_{\rm source}\), the complementary-Pfaffian bound and (15) give
\[
 \boxed{
 \left\|
 \frac{\int_{\mathrm{bad},\,U_k}
      e^{-S_j^+/g^2}\prod_iK_g\,dU\,d_C\lambda\,
      e^{-\lambda^TC(D_j^{\rm cov}+m)\lambda/2}P}
      {Z_{\rm ref}(U_k)}
 \right\|_\eta
 \le
 \frac{2M^n}{p_{\rm flat}}\,B_{\rm source}
               \mathbb P_g(\mathrm{bad}\mid U_k).
 }                                                            \tag{16}
\]
It includes the empty coefficient, every complementary minor and
full Majorana saturation. The bound is **not** obtained by dividing
a source coefficient by the pointwise vacuum Pfaffian.

Under the additional explicit coupling test in equation (21) of the
preceding note, flatness makes its terminal-energy condition automatic.
The probability on the right of (16) is at most
\(\exp[-c\varepsilon^2/(4\cdot5715127874082817\,g^2)]\).

For a complete source-free interaction of compact exterior norm \(v\),
the exact smallness test
\[
          v\le\log\left(1+\frac{p_{\rm flat}}{4M^n}\right)      \tag{17}
\]
gives \(Z_{\rm phys}(U_k)\ge Z_{\rm ref}(U_k)/2\).
The right side of (16) is then multiplied by \(2e^v\).
The interaction includes every scalar compensator, every quadratic
difference and every higher degree. Its generated value is not assumed
to satisfy (17).

## 6. Scope of the advance

The new result proves signed conditional normalization for the
specified full reference at a flat terminal background, and gives a
normalized, all-degree source bound on the actual grouped-history
complement there. Its proof retains the original compact denominators,
rough fields, thermal spin signs, winding and saturated sectors.

It concerns the gauge marginal **after every Majorana integration**.
The coefficient obtained by setting retained Majorana fields to zero
before their Berezin integration is a different function; its
nonvanishing logarithm is not proved by (15).

Extension to the entire allowed curved terminal domain, uniform local
support bounds, the full generated interaction and its tuned mass are
still required by C14/C15. This reference theorem earns no standalone
milestone completion credit.

