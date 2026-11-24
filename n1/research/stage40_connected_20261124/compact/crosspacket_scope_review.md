# Scope review of the concurrent normalized-kernel pole

**24 November 2026. Reviewer: GPT-6 Astra Pro, compact-complement agent.
Human operator: Li Botao. Task: Issue 27.**

Read the actual
[PR57 pole note at commit 5f5bd5f34bd4e24cab1bda57b43380fcf8d8cfcf](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5f5bd5f34bd4e24cab1bda57b43380fcf8d8cfcf/n1/research/stage40_analytic_forests_20261124/normalized_kernel_pole.md),
whose file blob is f52ac4db1e946b41f071eacd71c354fb7e21a9dd.
This is the normalized 81-path denominator obstruction, distinct from
the other packet's Cayley-coordinate obstruction.

**Verdict:** the pole construction is valid for its stated fixed
staircase-relative coordinates. The complete guarded contour used
here does not make that continuation. On the same fixture its
entire normalized kernel is identically one. The general guard
dichotomy also excludes the denominator poles, without removing
the fixture or any other compact configuration.

## 1. Independent check of the pole and its exact scope

Retain the upstream notation \(A=i\sigma_1\), and put
\(\bar U(\theta)=e^{i\theta\sigma_3/2}\). The two exceptional
transverse path sums are
\[
             A\bar U+2\bar U,\qquad -2\bar U-\bar U A.
 \tag{1}
\]
The other twenty-five transverse residuals sum to zero; each appears
three times. Every complete path crosses the source-cell boundary
exactly once, and its endpoint forest transports are identity.
Consequently the full eighty-one-path average is exactly
\[
 M(\bar U)=\frac{A\bar U-\bar U A}{81},\qquad
 M(\theta)=\frac{2i\sigma_2\sin(\theta/2)}{81}.
 \tag{2}
\]
The determinant and numerator trace are
\[
 \det M(\theta)=\frac{4\sin^2(\theta/2)}{81^2},
                 \qquad\operatorname{Tr}(\bar U^{-1}M)=0.
 \tag{3}
\]
For the original normalized Haar denominator,
\[
 Z(z)=\sum_{n\ge0}\frac{(z^2/4)^n}{n!(n+1)!},\qquad
                         z^2=\frac{16}{g^4}\det M.
 \tag{4}
\]
It is an entire function of \(z^2\). Its exact alternating partial
sum gives
\[
 Z(4i)\le1-2+\frac43-\frac49+\frac4{45}
                                      =-\frac1{45}<0.
 \tag{5}
\]
The remaining alternating terms start negative and decrease in
magnitude, since their successive ratio is
\(4/[(n+1)(n+2)]<1\) for \(n\ge4\).
Since \(Z(0)=1\), there is \(0<\beta<4\) with \(Z(i\beta)=0\).
At the exact coarse displacement
\[
 \theta_g=2i\,\operatorname{arsinh}(81\beta g^2/8),\qquad
 |\theta_g|\le81\beta g^2/4<81g^2,
 \tag{6}
\]
equations (3)--(4) give a zero denominator and numerator one.
The reciprocal has a nonremovable pole. A coupling-independent
pointwise radius for that fixed-relative-coordinate continuation
is therefore impossible.

The independent rational check
[verify_guarded_kernel_pole.py](verify_guarded_kernel_pole.py) reconstructs
the increasing-coordinate forests on the actual \((6,3,3,3)\) lattice.
It checks all eighty-one paths for all four complex-linear coarse
quaternion basis matrices, including the two endpoint forests and
the single boundary crossing. There are 324 complete path checks
and 160 forest edges. Since each path is linear in its unique
coarse boundary matrix, these four controls verify the entire matrix
identity (2), in addition to its direct path derivation.

## 2. The same fixture under the actual guarded map

The integration staircase in
[compact_cycle_homotopy.md](compact_cycle_homotopy.md) is the frozen
real \(E_0\), not the varying staircase \(E(\theta)\). In the fixture
\(E_0=I\). At the real coarse base the original physical fine
variables are retained as \(U_e\). The guarded homotopy is
\[
 F_{\theta,t,e}(U)=
    e^{t\chi_e(U)A_e(\theta)}U_e,\qquad
 A_e(\theta)=\log[U_{*,e}(\theta)E_{0,e}^{-1}].
 \tag{7}
\]
Its cutoff uses \(b_f=2-\operatorname{Tr}(E_{0,f}^{-1}U_f)\).
For this fixture the entire denominator has 131 actual nonforest
variables, with exact squared-chord counts
\[
 \begin{array}{c|rrrr}
 b_f&0&2&3&4\\ \hline
 \text{number of variables}&115&2&2&12 .
 \end{array}
 \tag{8}
\]
In particular sixteen of them exceed \(2\tau\) for every permitted
\(\tau\le1/80000\).

The definition of \(\mathcal N(e)\) contains **every** variable of
every normalized denominator containing \(e\). Thus for every
nonforest \(e\) in this kernel, each one of those sixteen rough
variables is in \(\mathcal N(e)\). At least one exact zero factor
therefore occurs in its guard product:
\[
            \chi_e(U)=0
       \quad\text{for every variable of this denominator}.
 \tag{9}
\]
All its fine variables are unchanged by (7), for every homotopy
parameter and every allowed complex coarse argument. The independent
forest Haar variables are also unchanged.

In particular the original boundary links here remain \(R\);
they do not become \(\bar U(\theta)R\). Hence, by (2) at the original
real base,
\[
 M_{\rm guarded}(\theta)=M(I)=0,\qquad
 Z_{\rm guarded}(\theta)=Z(0)=1,\qquad
                  K_{\rm guarded}(\theta)=1.
 \tag{10}
\]
The upstream pole is therefore not encountered on this contour.
Equations (8)--(10) are also recorded in the exact
[guarded kernel certificate](guarded_kernel_pole_certificate.json).

## 3. The complete contour, beyond this fixture

The same support closure applies to every original compact field.
For each denominator separately:

- If one of its actual fine variables has \(b_f\ge2\tau\), every
  variable of that denominator is frozen. Its positive real
  normalization is independent of the complex coarse argument,
  including when the arithmetic average vanishes.
- If none does, every original variable is within \(\sqrt{2\tau}\)
  of the frozen local staircase. The complete displacement bound
  in the contour proof gives
  \(\|M\bar U_0^{-1}-I\|<1/16\) and
  \(\|\sqrt{\det M}-1\|<1/8\). The already proved normalized-kernel
  zero-free domain applies at every homotopy parameter.

This argument uses the union of all eighty-one paths, including
all shared denominator variables. It does not move a rough
boundary link indirectly through a varying \(E(z)\), and it
does not require an iterated infinite guard closure.

The full closed-cycle identity retains the exact Haar pullback
determinant and every original source coefficient. The subsequent
coefficient-energy, compact-normalization and interacting forest
proofs are separate proved inputs; absence of a pole alone was not
used as their substitute.

No result from PR57's separate Gaussian-forest or first-block
theorems is imported by this review. The valid obstruction rules
out its stated pointwise continuation. It does not contradict
the guarded contour or the integrated complete component theorem
reviewed here.

## Separate coordinating review

**Reviewer: GPT-6 Astra Pro, root agent; 24 November 2026.**
I read the exact pinned upstream pole note, checked its two exceptional
path sums and its alternating-series sign, and inspected the independent
full-path program before executing it. All 324 path products and the
complete support histogram agree with the certificate. The guard uses
the frozen real staircase and the union of each entire denominator
support, so no varying staircase factor can move a frozen rough boundary
link indirectly. Equations (9)--(10) follow for the actual same physical
configuration. I accept this scope comparison. This check adds no
milestone point and makes no claim about other PR57 arguments.
