# Normalized compact grouped-history complements

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Date: 2026-11-24 (America/Los_Angeles). Issue #68, Wilson–Majorana,
bounded continuation of C15. Input: canonical
dc83e119eb1fd5ed4f85ca69f6e56087546cc824 and this packet at
ff9f764c10e2c1f52717f777ba68581081936e0e. Independent AI review is required.

## 1. Exact inputs and scope

This note proves normalized estimates on the **entire compact history
integral**, with every original kernel denominator. It uses:

- [Uniform compact history coercivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/44cb51e63b4aa93699708c6d999fc589025ec88a/n1/research/october_ym_majorana_20261124/history_scalar/physical_history_coercivity.md),
  equations (1), (2), (9), with its separately attributed proof.
- [Original normalized kernel and compact fillings](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage40_20261124/compact/averaged_compact_coercivity.md),
  equations (3)–(10).
- [Complete positive-reference comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/compact/positive_reference_wilson_comparison.md).
- The actual history domain in equations (3)–(4) of
  [the curved grouped fermion mean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e51bd277c53871d6c9575017e9c8592c8a33c8f2/n1/research/stage45_20261124/curved_grouped_fermion_mean.md).
  The present probability estimate does not assume that draft's inverse theorem.

Group \(k\ge1\) actual scale-three kernels; their common positive width is
\(g\le1\). The starting scalar reference may have any free-family depth
\(j\ge0\). Denote the complete gauge fields by \(U_0,\ldots,U_k\), and
their site counts by \(V_i=81^{k-i}V_k\). All periodic identifications,
winding paths and holonomies remain. The reference comparison is
\[
 cS_W\le S_j^+\le C_{\rm gauge}S_W,\qquad
 C_{\rm gauge}=c+M_{\rm gauge}^2+1,\qquad 0<c\le1.
 \tag{1}
\]
Here \(M_{\rm gauge}\) is the convolution bound in the positive-reference
source. At \(j=0\), \(S_0^+=S_W\), and the same two-sided bounds are valid.

Use the existing relative kernel potential \(V_g\) and common-path value
\(K_0(g)\). The exact full scalar history energy is
\[
 S_j^+(U_0)+\sum_{i=1}^k\sum_e V_g(U_{i,e},U_{i-1}).
 \tag{2}
\]
The history's unnormalized density is exactly the exponential of minus
(2) divided by \(g^2\), times \(K_0(g)\) once per outgoing edge.
The latter factor is independent of every history variable.

A bad history means that at least one first-level plaquette has
\(\|I-U_{0,p}\|>\varepsilon\), or at least one intermediate outgoing
link differs by more than \(\varepsilon\) from its original straight
three-link path in the preceding field. These are precisely the
complements of the two real-domain tests in the grouped-mean source.
The indicator is only a term in an exact decomposition of the full
integral. No configuration is removed.

## 2. A common energy barrier, independent of grouping depth

The complete history source gives
\[
 C=27^4\,48\cdot448(189\sqrt2/2)^2
   =204111709788672,
 \qquad
 28C+1=5715127874082817.
 \tag{3}
\]
For every intermediate level,
\[
 S_W(U_i)\le
 C\left[S_W(U_0)+\sum_{s=1}^i\sum_e V_g(U_{s,e},U_{s-1})\right].
 \tag{4}
\]
The elementary outgoing-edge estimate from the full 81-path filling is
\[
 \|U_{i+1,e}-T_e(U_i)\|^2
 \le4d_e(U_i)+V_g(U_{i+1,e},U_i),
 \qquad \sum_e d_e(U_i)\le7S_W(U_i).
 \tag{5}
\]
All terms here are nonnegative. A failed link test therefore implies
\[
 \varepsilon^2
 <28S_W(U_i)+V_g(U_{i+1,e},U_i)
 \le (28C+1)
 \left[S_W(U_0)+\sum_{s=1}^k\sum_eV_g(U_{s,e},U_{s-1})\right].
 \tag{6}
\]
A failed initial plaquette test instead gives \(S_W(U_0)>2\varepsilon^2\).
Combining either case with (1) proves, on every bad history,
\[
 \boxed{\quad
 S_j^+(U_0)+\sum_{i=1}^k\sum_eV_g(U_{i,e},U_{i-1})
 \ge\frac{c\varepsilon^2}{5715127874082817}.
 \quad}
 \tag{7}
\]
For the formulas below, \(b_\varepsilon\) denotes precisely the explicit
positive quantity on the right of (7). It is an energy constant, not the
free-family blocking factor \(b=3^j\).

### 2.1 A stronger full nested-forest coercivity consequence

This additional derivation was contributed during the independent AI
review by the separate agent quartic_full_space_review.
In compatible nested forest coordinates, the original one-step compact
inequality bounds the complete nonforest chord sum at level \(i\) by
\[
 1704\left[S_W(U_i)+\sum_eV_g(U_{i+1,e},U_i)\right].
\]
Use (4) and \(C\ge1\) before summing over \(i\). Each bracket is at most
\[
 C\left[S_W(U_0)+\sum_{s=1}^k\sum_eV_g(U_{s,e},U_{s-1})\right].
\]
Consequently the sum over every level obeys the stronger full-space bound
\[
 \boxed{
 \sum_{i=0}^{k-1}\sum_{e\ {\rm nonforest}}
       \|I-e^{iw_{i,e}\cdot\sigma/2}\|^2
 \le\frac{1704kC}{c}
       \left[S_j^+(U_0)+\sum_{s=1}^k\sum_eV_g(U_{s,e},U_{s-1})\right].
 }                                                            \tag{7a}
\]
Parent gauge changes lift constantly on their child cells; they preserve
the already fixed child forest and only conjugate its relative links.
Their chords and the original compact measures are unchanged.
The estimate is valid on every full compact history, at arbitrary
terminal curvature and holonomy. At fixed finite group and volume the
uniform normalized-kernel limit gives the same inequality with every
\(V_g\) replaced by its classical cost \(4(t-q)\).
In particular, the classical Wilson history has \(c=1\).
This linear dependence on \(k\) is stronger than the previously available
exponential nested-forest constant for sufficiently large \(k\).

## 3. Haar balls and every normalization factor

A full SU(2) link with Pauli angle at most \(g\le1\) lies within
fundamental chord \(g/2\) of its center. Its normalized Haar mass is
\[
 \frac{g-\sin g}{2\pi}\ge\frac{g^3}{3\pi^3}.
 \tag{8}
\]
The inequality follows by integrating
\(\sin u\ge2u/\pi\) on \(0\le u\le g/2\le\pi/2\).

If all \(4V_0\) first-level links lie in this ball about identity,
every plaquette chord is at most \(2g\). Consequently
\[
 Z_{\rm gauge}:=\int e^{-S_j^+(U_0)/g^2}\,dU_0
 \ge e^{-48C_{\rm gauge}V_0}
          \left(\frac{g^3}{3\pi^3}\right)^{4V_0}.
 \tag{9}
\]
This is an integral over an event inside the original full domain,
not a restriction of that domain.

For the actual kernel normalizer, set \(h=4/g^2\). Its definition gives
\[
 K_0(g)^{-1}
 =\int e^{-h(1-\operatorname{Tr}W/2)}\,dW.
\]
On the same Haar ball,
\(h[1-\cos(g/2)]\le1/2\). Hence
\[
                  K_0(g)\le e^{1/2}3\pi^3g^{-3}.             \tag{10}
\]
There are exactly
\[
 \sum_{i=1}^k4V_i=\frac{V_0-V_k}{20}
 \tag{11}
\]
kernel edges, with all multiplicities retained. Integrating the terminal
variables successively using the **normalized** kernels gives the exact
denominator \(Z_{\rm gauge}\).

Write \(\mathbb P_g\) for that normalized positive full-history integral.
Equations (7), (9), (10) imply
\[
 \boxed{
 \mathbb P_g(\mathrm{bad})
 \le
 e^{48C_{\rm gauge}V_0+(V_0-V_k)/40}
 (3\pi^3)^{4V_0+(V_0-V_k)/20}
 g^{-(243V_0-3V_k)/20}
 e^{-b_\varepsilon/g^2}.
 }
 \tag{12}
\]
This estimate is uniform in the starting free-family depth \(j\).
It displays its complete dependence on the grouping size and volume.
It must not be called a volume-uniform local-activity estimate.

For a concise fully explicit coupling test, let \(K_{\rm full}\) be the
logarithm of the constant prefactor in (12), and \(D_{\rm full}\) its
positive power of \(g^{-1}\):
\[
 \begin{split}
 K_{\rm full}
 &=48C_{\rm gauge}V_0+\frac{V_0-V_k}{40}
  +\left[4V_0+\frac{V_0-V_k}{20}\right]\log(3\pi^3),\\
 D_{\rm full}&=\frac{243V_0-3V_k}{20}.
 \end{split}                                                   \tag{13}
\]
For \(0<g\le1\), the elementary inequality
\(\log(1/g)\le g^{-1/2}\) gives
\(K_{\rm full}+D_{\rm full}\log(1/g)
 \le(K_{\rm full}+D_{\rm full})g^{-1/2}\).
Thus
\[
 g\le\min\left\{1,
 \left[\frac{b_\varepsilon}
              {2(K_{\rm full}+D_{\rm full})}\right]^{2/3}\right\}
 \quad\Longrightarrow\quad
 \mathbb P_g(\mathrm{bad})\le e^{-b_\varepsilon/(2g^2)}.
 \tag{14}
\]
For completeness, with \(t=\log(1/g)\ge0\),
\(e^{t/2}\ge1+t/2+t^2/8>t\); the difference of the quadratic lower
bound and \(t\) is \([(t-2)^2+4]/8>0\).

## 4. A normalized estimate at a prescribed terminal gauge field

Fix the full terminal field \(U_k\), including its holonomies.
Use the exact nested staircase history \(U_i=E^{k-i}(U_k)\).
Every complete path mean equals its outgoing link on this history;
every \(V_g\) vanishes. The Wilson count is exactly
\[
                S_W(E^k(U_k))=9^kS_W(U_k).                  \tag{15}
\]
No assertion is made that this history minimizes the action.

Vary each integrated link at levels \(0,\ldots,k-1\) within Pauli
angle \(g\) of its staircase value, keeping the entire terminal field
fixed. A fine plaquette changes by at most \(2g\), so
\[
 S_W(U_0)\le2\,9^kS_W(U_k)+96V_0g^2.                       \tag{16}
\]
Each original root–line–root word contains at most \(8+3+8=19\)
link occurrences. Its outgoing link contributes at most one further
varying factor. Thus every path-to-output chord on this event is at
most \(10g\), and the exact upper bound
\(V_g\le2\cdot81^{-1}\sum_r\|U_{i,e}-P_r\|^2\) gives
\[
                        V_g\le200g^2.                     \tag{17}
\]
Repeated occurrences and small quotient tori only retain these
occurrence counts; they do not increase the maximum word length.

After canceling \(K_0(g)\) on both sides of this conditional ratio, its
denominator is bounded below by
\[
 \left(\frac{g^3}{3\pi^3}\right)^{4\sum_{i=0}^{k-1}V_i}
 \exp\left[
 -\frac{2C_{\rm gauge}9^kS_W(U_k)}{g^2}
 -96C_{\rm gauge}V_0-200\sum_{i=1}^k4V_i\right].
 \tag{18}
\]
The normalized positive conditional probability consequently satisfies
\[
 \boxed{
 \mathbb P_g(\mathrm{bad}\mid U_k)
 \le e^{K_{\rm cond}}g^{-D_{\rm cond}}
 \exp\left[-\frac{
 b_\varepsilon-2C_{\rm gauge}9^kS_W(U_k)}{g^2}\right],
 }
 \tag{19}
\]
where every factor is explicit:
\[
 \begin{split}
 K_{\rm cond}
 &=96C_{\rm gauge}V_0+10(V_0-V_k)
       +\frac{81(V_0-V_k)}{20}\log(3\pi^3),\\
 D_{\rm cond}&=\frac{243(V_0-V_k)}{20}.
 \end{split}                                                   \tag{20}
\]
In particular the exact tests
\[
 S_W(U_k)\le\frac{b_\varepsilon}{4C_{\rm gauge}9^k},
 \qquad
 g\le\min\left\{1,
 \left[\frac{b_\varepsilon}
 {4(K_{\rm cond}+D_{\rm cond})}\right]^{2/3}\right\}
 \tag{21}
\]
give
\[
              \mathbb P_g(\mathrm{bad}\mid U_k)
                    \le e^{-b_\varepsilon/(4g^2)}.           \tag{22}
\]
Equation (21) is a bound on total terminal Wilson energy.
A fixed local plaquette threshold on arbitrarily large tori does not
imply it. This limitation is part of the theorem.

## 5. Every Majorana source coefficient, including saturation

Use the complete starting reference matrix, mass interval and signed
normalizer of PR82, on the actual starting torus with \(V_0\) sites.
Let \(n=6V_0\), \(M\) be that source's full matrix-norm bound,
\(h=M^{-1/2}\), and \(Z_{\rm ref}\ge zZ_{\rm gauge}>0\)
its proved signed normalization. These are the source constants,
not the gauge convolution constant \(M_{\rm gauge}\).

Let \(P(U_0,\ldots,U_k,\lambda;\eta)\) be any complete polynomial in
all original Majorana fields and all external source marks.
At the prescribed source radii, suppose its full compact supremum of
the exterior decomposition norm at row radius \(h\) is at most
\(B_{\rm source}\). History-dependent transports, all induced
polynomials and every contact must occur in this same \(P\).
The source's complementary-Pfaffian estimate applies through all
singular fibers and gives
\[
 \left\|
 \frac{\int_{\mathrm{bad}} e^{-S_j^+/g^2}
    \prod_iK_g\,dU_0\cdots dU_k\,
    d_C\lambda\,
    e^{-\lambda^TC(D_j^{\rm cov}+m)\lambda/2}P}
       {Z_{\rm ref}}
 \right\|_\eta
 \le\frac{M^n}{z}B_{\rm source}
                         \mathbb P_g(\mathrm{bad}).         \tag{23}
\]
Intermediate Majorana kernels may first be integrated exactly into
\(P\); their mean maps and complete contact exponential must then
remain in its norm. Alternatively \(P\) can be an original polynomial
already written on the fine fields. Neither procedure uses a physical
Dirac inverse.

If a complete source-free perturbation has compact exterior norm at
most \(v\) and satisfies
\[
                 \frac{M^n}{z}(e^v-1)\le\frac12,           \tag{24}
\]
the same elementary full exponential estimate gives
\(Z_{\rm phys}\ge Z_{\rm ref}/2\), and the right side of (23)
is replaced by
\[
              2\frac{M^n}{z}e^vB_{\rm source}
                         \mathbb P_g(\mathrm{bad}).         \tag{25}
\]
The entire interaction, including scalar compensation, must obey (24).
No property of the actual generated interaction is inferred from it.

## 6. What is now proved and what remains

The deterministic history energy has been converted into a normalized
full-history estimate, with every Haar volume and normalized-kernel
factor displayed. Its all-degree signed source extension uses
complementary Pfaffians, rather than an invalid division by a
possibly vanishing vacuum Pfaffian.

The fixed grouping may be the \(k=64\) used by PR82. Constants are
independent of the starting free depth, but explicitly depend on
\(81^kV_k\). These are finite-volume reference results. They do not
supply the volume-uniform relative local-activity bound, the complete
nonlinear reference, a critical trajectory or the actual next-input
interaction theorem. The original C14 and C15 criteria remain open.

