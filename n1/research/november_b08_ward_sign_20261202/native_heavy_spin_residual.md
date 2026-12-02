# Exact native heavy-spin residual at the negative endpoint

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, `/root/actual_sign`. Original Wilson–Majorana B08.3, Issue 150.
This additive calculation preserves every original field and the full
open spinor index. It is an exact identity for the original signed
two-source coefficient. It does not establish the interacting endpoint
sign at the prescribed coupling.

## 1. Immutable conventions

Use equations (2), (4), (9), (10), (13), and (19) of the original
[current and Ward identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.
The existing covariant shift \(T_\mu\) is unitary on the complete adjoint
spinor space; \(T_0\) includes the antiperiodic seam. On curvature the
same notation means the adjoint transport with periodic continuation.
The existing centered derivative is
\(\nabla_\mu^c=(T_\mu-T_\mu^\dagger)/2\).

At the exact mass \(m=-1/2\), the full original Wilson matrix is

\[
\begin{aligned}
D_W(-1/2)={}&
\frac12-\frac{T_0+T_0^\dagger}{2}
       +\gamma_0\nabla_0^c\\
&+\sum_{i=1}^3\left[1-\frac{T_i+T_i^\dagger}{2}
                           +\gamma_i\nabla_i^c\right].
\end{aligned}
\tag{1}
\]

Equation (1) is a decomposition of the full matrix, with its entire
spatial Wilson–Dirac part retained in the second line.

## 2. Full-spinor temporal factorization

Unitarity of the single temporal shift gives the exact identity

\[
\left(\frac{T_0+T_0^\dagger}{2}\right)^2
-(\nabla_0^c)^2=I.
\tag{2}
\]

The temporal shift commutes with \(\gamma_0\). Multiplying the complete
factors in (2), and using \(\gamma_0^2=I\), yields

\[
\boxed{
\nabla_0^c-\frac34\gamma_0
=\gamma_0
 \left[\frac12+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]
 \left[\frac12-\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right].}
\tag{3}
\]

For example, the product of the two square brackets is
\(\gamma_0\nabla_0^c-3I/4\): the terms linear in
\((T_0+T_0^\dagger)/2\) cancel, and the remaining scalar part is
\(I/4-I=-3I/4\). This verifies the sign in (3).

The operator
\((T_0+T_0^\dagger)/2+\gamma_0\nabla_0^c\) is unitary by (2).
Consequently the complete left factor has the volume-independent bound

\[
\left\|\gamma_0
 \left[\frac12+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]\right\|
\le\frac32.
\tag{4}
\]

This proof uses no diagonal spinor selection and retains both thermal
orientations. The temporal factor in the second bracket also obeys

\[
\begin{aligned}
&\left[\frac12-\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]^\dagger
 \left[\frac12-\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]\\
&\hspace{25mm}=\frac54I-\frac{T_0+T_0^\dagger}{2}
\ge\frac14I.
\end{aligned}
\tag{5}
\]

Equation (5) is a statement about the displayed temporal factor. The
spatial terms in (1) are still present in the actual matrix.

## 3. Original cofactor identity, including singular backgrounds

Substitute (1) into (3). At an invertible original background this gives

\[
\begin{aligned}
\left(\nabla_0^c-\frac34\gamma_0\right)D_W(-1/2)^{-1}
={}&\gamma_0
 \left[\frac12+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]\\
&-\gamma_0
 \left[\frac12+\frac{T_0+T_0^\dagger}{2}
                         +\gamma_0\nabla_0^c\right]
 \sum_{i=1}^3\left[1-\frac{T_i+T_i^\dagger}{2}
                           +\gamma_i\nabla_i^c\right]D_W(-1/2)^{-1}.
\end{aligned}
\tag{6}
\]

Multiply every term of (6) by the original oriented factor
\(\operatorname{Pf}(CD_W(-1/2))/\operatorname{Pf}(C)\).
Every entry of

\[
\frac{\operatorname{Pf}(CD_W(-1/2))}{\operatorname{Pf}(C)}D_W(-1/2)^{-1}
\tag{7}
\]

is an entire two-source Pfaffian cofactor: multiplying on the right by
the fixed charge-conjugation matrix or its inverse merely changes the
existing convention for the second external Majorana row. Therefore
(6), after this multiplication, is a polynomial identity and extends
through every singular background. The extension follows directly from
the adjugate identity for the full skew matrix \(CD_W(-1/2)\); it does not
assume positivity of a background Pfaffian or divide the physical
integral by a background inverse.

The first term of (6) has temporal support \(\{0,1,-1\}\) modulo the
period. The original site currents at \(t=N/3\), with \(3\mid N\) and
\(N\ge36\), are separated from this support. With additional source
rows, the corresponding contacts must instead be retained by the full
ordered Berezin rule in source equation (13).

Thus the exact separated fermion residual is the second line of (6),
with the spatial Wilson–Dirac operator acting inside the original
two-source coefficient. Integrating its entire cofactor against the
original compact Wilson weight preserves (6) at every finite coupling,
including \(\beta=4\log N\).

## 4. The full clover product has additional coefficient differences

The current contains the complete curvature coefficient
\(\gamma(F^a)\) defined in the pinned source. Its ordinary centered
time derivative obeys the following exact product rule, with the
original color contraction and full spinor output:

\[
\begin{aligned}
\partial_0^c\sum_a\gamma(F^a)\lambda^a
={}&\sum_a\gamma(F^a)(\nabla_0^c\lambda)^a\\
&+\frac12\sum_a\bigl[
 \gamma((T_0F-F)^a)(T_0\lambda)^a
-\gamma((T_0^\dagger F-F)^a)(T_0^\dagger\lambda)^a
\bigr].
\end{aligned}
\tag{8}
\]

The second line follows by subtracting and adding the unshifted
coefficient in each of the two original products. Its curvature
transport is periodic and its gluino transport contains the original
antiperiodic sign. Equation (8) retains every clover plane and leaf.

Inserting (3) into the first line of (8) leaves three complete types of
term: the full coefficient \(3\gamma(F^a)\gamma_0\lambda^a/4\), the
spatial Wilson–Dirac mark from (6), and the exact separated contact.
The curvature coefficient cannot be commuted past \(\gamma_0\)
uniformly across its planes. The original electric coefficient
anticommutes with \(\gamma_0\), whereas the magnetic coefficient
commutes with it. The complete electric–full mixed rows therefore
remain distinct when converting (8) to the two original spinor
readings.

Spatial summation by parts can move the spatial derivatives in (6)
from the gluino onto the transported curvature coefficient. It gives
new curvature-difference source rows; it does not turn them into
scalar plaquette multipliers on the unchanged current. Applying the
full Ward identity preserves its Wilson insertion, product, Bianchi,
and force defects. Its equation (19) also retains the point-split
three-fermion term. The original source explicitly rules out removing
that term by a coincident continuum identity.

## 5. Why the available current-weighted gauge forms do not finish (6)

The established gauge kinetic and plaquette estimates act on the
entire propagated original current column. They bound gauge
half-conjugation errors or multiplication by a nonnegative plaquette
function on that same column. The spatial Wilson–Dirac mark in (6)
acts on the gluino within the curvature source before propagation.
The coefficient differences in (8) also change that source.

A direct domination of the spatial mark by plaquette multiplication
is false even as an operator statement. At an exactly flat connection
the plaquette function vanishes. For any allowed period divisible by
12, the full original spatial Wilson–Dirac operator has the exact
Fourier value at \(k=(\pi/2,0,0)\)

\[
\sum_{i=1}^3
 \left[1-\frac{T_i+T_i^\dagger}{2}+\gamma_i\nabla_i^c\right]
=I+i\gamma_1,
\qquad
(I+i\gamma_1)^\dagger(I+i\gamma_1)=2I.
\tag{9}
\]

Equation (9) tests a proposed full-operator inequality; it leaves the
actual physical sums unchanged. It shows why small curvature alone
does not control the gluino spatial momentum. The actual long thermal
arcs can suppress this momentum, but that suppression requires a
relative estimate for the marked complete source. The available
transfer-energy estimate is extensive and does not supply this
fermionic spatial-source comparison.

The ordered electric calculation gives a second check of the same
scope. Equations (20)–(21) of
[complete adjoint bilinear transport and centered Wilson score](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md),
blob `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`, retain the
differentiated full coherent density/source and the electric source
column. Its controlled score form acts on the full original current;
the source explicitly does not identify these other columns with it.
The exact uncentered color identity is in
[complete color-traced remainder](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/additive_sources/complete_color_traced_remainder.md),
blob `82d971e5d800ed2eab2121ef6b3b9adf6c194d92`.

The new exact reduction is (3)–(8), with the coefficient bound (4).
It identifies the specific full marked sources still requiring a
relative estimate. It supplies no bound below the compact comparator's
\(1/4\) singular margin, so it does not establish
\(P_N(-1/2,4\log N)<0\) and requests no score credit.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/actual_sign`.
