# R186: the cube-orientation compensation has a nonzero actual signed H³ coefficient

D06 / Issue #300, evidence PR #303. Original Wilson–Majorana,
Renko6626, native ChatGPT Astra. Parent
13a46b8e247243f560169d9fbc14095dc7b42605; observed main
d65fb0c241e1230ee64617846ee531ca4fd7ebfd; frozen D06
496b64b7c802cf87e13431a8b22630ea45a352a2.
Use [R185's original anchored split](anchored_cube_orientation185.md),
[R181's actual first Wilson moment](first_moment_signed_ibp181.md),
and the original AP/P [signed finite-read limit][patch].
This is a nonzero **signed averaged** coefficient for an explicit
fixed reader, not a weak-field spike alone, and not a nonzero
physical angular defect of the complete source.

**Result.** Take the raw-minus-six-order-compensated
\(W_{\rm br}^{\rm ord}-W_{\rm br}^{\rm sym}\) row, fixed Hodge
polynomial \(R_M=1\), displacement \(\nu=1\) and emitted temporal
link \(e=(o,\mu=0)\), with unit profile in the tested endpoint row.
Test its actual Wilson moment \(O_\Delta=\operatorname{Tr}(H^3Y_\Delta H)\)
against two copies of the fixed real adjoint loop reader \(F\)
constructed in §3. Then, on the original signed AP/P law, uniformly
over the #528 mass interval \(J\Subset(-1,\infty)\),
\[
    \beta^4\,\kappa_P(O_\Delta,F,F)=-12288+o(1).                    \tag{1}
\]
Here \(N\ge36\), \(4\le\beta\le B_0\log N,\ \beta\to\infty\), and
all words and support diameters stay fixed. The two original
gauge-motion contacts are exactly zero for this chosen reader
because neither it nor its rebasing paths uses the active link.
For general readers the contacts are retained and subtracted.
Changing the direction of the compensation changes the sign
in (1). The row and reader are described below independently
of \(N,\beta,m\). No rational resolvent, physical-scale source family
or growing summation is covered.

## 1. Exact six-order collapse and actual normalized Haar coefficient

In an increasing ordered triple set
\(A=(a,b,c)=(B_{ij},T_jB_{ik},B_{jk})\) and
\(A'=(d,e,f)=(T_iB_{jk},B_{ik},T_kB_{ij})\) at the same root
(in this paragraph \(e\) in the tuple is a face coefficient,
not the output link). Then \(E=d+e+f-a-b-c=d_2 B\).
Complete reversal negates and reverses both triples, reversing
the ordered bracket sum. So the six signed terms pair into three,
\[
 E_{\rm br}^{\rm sym}=(E_{\rm br}^{\rm ord}(ijk)
              -E_{\rm br}^{\rm ord}(ikj)-E_{\rm br}^{\rm ord}(jik))/3 .
\]
Both adjacent-swap identities of R185 now give the exact identity
\[
 \Delta E=E_{\rm br}^{\rm ord}-E_{\rm br}^{\rm sym}
       =-\tfrac23[Z,E],\qquad Z=a-c+d-f .                            \tag{2}
\]
The difference of the two \(W_{\rm br}\) fields is \(d_2^*\Delta E\)
with no change of the independently equivariant \(C_{\rm br}B\).
The stored increasing triple in (2) is extended by the exterior
sign; the polynomial stencil does not treat differently ordered
raw evaluations as an exterior field. The true \(E=d_2B\) has
its quadratic leading part \(E_{\rm br}^{\rm ord}\) and a local
cubic remainder from R179. Thus (2) contains at least three
actual plaquette chords, and its cubic weak term is obtained
by substituting the two-face brackets in \(E\) and ordinary
shifts for the outer transports.

For the original E14 fourth-leaf row choose \(R_M=1\) and
\(V_\Delta=(1/4)[-2Q_\mu(I+T_\nu^*)d_2^*\Delta E]_{\nu\mu}(o)\).
This is the left tangent of the **emitted** link \((o,\mu)\),
not the input plane force link. It is one finite polynomial
endpoint piece, not the full E14 generator. Use both physical
Wilson hoppings \(Y_\Delta H\), write \(Y_\Delta\) in the original
Haar left-link orthonormal Lie basis, and perform the exact
R181 Haar–Berezin identity. Put \(S_i=\beta(F_i-F_i^{flat})\),
\(D_\beta=\beta\operatorname{div}_{\rm Haar}Y_\Delta\),
\(J_\Delta=-\lambda^\top C(Y_\Delta D_W)\lambda/2\), and
\(T_\Delta=4\sum_p(\operatorname{Tr}_fQ_p-2)Y_\Delta E_p\).
With the actual
\(C_\Delta=\operatorname{Cov}_P(Y_\Delta F_1,F_2)
             +\operatorname{Cov}_P(F_1,Y_\Delta F_2)\),
\[
 \begin{split}
 \beta^4\{\kappa_P(O_\Delta,F_1,F_2)-(8/\beta)C_\Delta\}
   ={}&8\,\kappa_P(D_\beta,S_1,S_2)\\
     &+8\beta^{-1/2}\kappa_P(\beta^{3/2}J_\Delta,S_1,S_2)
       +\beta^{-1}\kappa_P(\beta^3T_\Delta,S_1,S_2).
 \end{split}                                                       \tag{3}
\]
Here \(O_\Delta=8Y_\Delta E_g+T_\Delta\) and \(T_\Delta\)
has at least six genuine chords. The bilinear \(J_\Delta\)
has at least three; its use requires no pointwise Pfaffian
division or dropped seam. Haar differentiation loses at most
one chord in the divergence, with a two-chord leading coefficient
\(\mathcal D_\Delta(X)\). All terms in (3) are actual fixed-degree
gauge-invariant point polynomials in the sense of #528 after
scaling, with bounded coefficients, on a fixed time interval.
That theorem gives limit \(8\kappa_G(\mathcal D_\Delta,S_1^G,S_2^G)\)
against the **same finite-torus** Gaussian curl covariance,
with uniform \(o(1)\); the two explicitly suppressed terms in
(3) are \(o(1)\). There is no required rate for the finite-read
limit and no replacement by an infinite-torus estimate.

## 2. Leading Haar divergence in the actual color and face units

Identify \(-i\sigma_a\) with the unit imaginary quaternion axes,
so \(T_a=-i\sigma_a/2\) is orthonormal for
\(\langle U,V\rangle=-2\operatorname{Tr}(UV)\). In quaternion
coordinates this pairing is \(4\,U\cdot V\). The \(\sqrt\beta(Q-1)\)
limit has imaginary vector \(X_p\), hence \(B_p^{G}=X_p/4\).
For each transported face incidence \(n_e(p)\in\{-1,0,1\}\)
at its **actual stored link** \(e\), the leading left derivative
of \(B_p\) is \(n_e(p)T_a/4\). Transport derivatives leave three
chords, because the connection factors are differentiated
without destroying any of the face differences. In (2) differentiating
\(Z\) gives a multiple of \(T_a\) at leading order and its self
bracket trace with \(T_a\) is zero. In \(E_{\rm br}\) the derivative
of \(2[B_r,B_s]\) is
\(\tfrac12[T_a,n_e(r)B_s-n_e(s)B_r]\) at leading order.
For two triples write their incidence-contraction difference
\[
 L_e(X)=
 \sum_{r<s}\{n_e(r)X_s-n_e(s)X_r\}_{A}
 -\sum_{r<s}\{n_e(r)X_s-n_e(s)X_r\}_{A'}.
\]
Write \(Z(X)\) for the same \(a-c+d-f\) combination **in the
\(X\) units**, with all oriented faces and shifted roots.
In the orthonormal Lie basis
\(\sum_a\langle T_a,[Z,[T_a,L]]\rangle=2\langle Z,L\rangle\)
by the three-dimensional vector triple product. Substituting
the \(B=X/4\) factors into (2) yields the scalar cube coefficient
\[
       \mathcal D_{\rm cube}(X)=-\tfrac16\, Z(X)\cdot L_e(X).        \tag{4}
\]
Then use the exact signed exterior orientation and the ordinary
transport limits in \(d_2^*\) and \(-\tfrac12 Q_\mu(I+T_\nu^*)\).
Everything is isotropic in color: write
\(\mathcal D_\Delta(X)=\sum_{a=1}^3(X^{(a)})^T A_\Delta X^{(a)}\)
with a real symmetric, finite support one-color matrix \(A_\Delta\).
An actual weak-link dual Taylor replay of the six raw face circuits,
not only the vector formula (4), checks this derivative below.

## 3. A compact exact curl reader that avoids the active link

In lattice offsets about \(o\), set \(y=-e_1-e_2\) and take the
single-link 1-cochain \(v_1(y)=1\), all other coefficients zero.
Here \(e_j\) denote the coordinate unit vectors, not the marked
link. Put \(u=d_1v\). The only six nonzero face coefficients of \(u\)
in the increasing positive face basis are
\[
\begin{array}{c|c|r}
 \text{root}&\text{indices}&u\\ \hline
 y-e_0&01&1\\
 y&01&-1\\
 y-e_2&12&-1\\
 y&12&1\\
 y-e_3&13&-1\\
 y&13&1
\end{array}
\]
so \(\|u\|^2=6\). Each oriented face contains the common spatial
link \((y,1)\); cyclically rebase at \(y\), or use the elementary
one-edge rebasing path. In a fixed order take the product of these
six **actual** fundamental face holonomies, with exponent \(u_p\)
on each rebased face, and define \(F\) as its adjoint trace.
This is literally a real finite closed Wilson-word reader.
The two temporal faces have spatial time-link endpoints with
coordinate \(x_2=-1\), and the remaining faces and the rebasing
can be chosen not to use the active \((o,0)\). Thus \(Y_\Delta F=0\)
exactly, with both contacts zero even for the coincident pair
of readers. Since the quaternion product has linear imaginary
coefficient \(\sum_p u_p X_p\), the exact adjoint quaternion trace
\(3-4|\operatorname{Im}U|^2\) gives
\(S^G=-4\sum_a (u^T X^{(a)})^2\).

To compute (4) at \(X^{(1)}=u,\ X^{(2)}=X^{(3)}=0\), the only
nonzero cube in the output stencil is \(012\) at \(y\).
There \((a,b,c)=(-1,0,1)\), \((d,e,f)=(0,0,0)\) in the
chosen single color, and the only nonzero link incidences are
\(n_e(b)=n_e(f)=-1\). Hence \(Z(X)=-2\), \(L_e(X)=-2\), and
the scalar cube value is \(-2/3\) by (4).
Using \((d_2^* E)_{\nu\mu}=\sum_{i\ne\nu,\mu}
(T_i^*-I)E_{i\nu\mu}\), the nonzero lower cube contribution
is at \(y+e_2=-e_1\) with exterior sign
\(\operatorname{sgn}(2,1,0)=-1\), so its scalar is \(2/3\).
All remaining shifted terms \(d_2^*\) under this output row
vanish on \(u\). At \(o\) the operator \(Q_0(I+\tau_1^{-1})\)
therefore gives twice this value, and the row factor
\(-1/2\) gives
\[
                   u^T A_\Delta u=-2/3.                             \tag{5}
\]
The signs of (4) and (5) are tied to the declared raw-minus-sym
direction and these explicit incidences.

The actual covariance \(P_N\) in #528 projects to periodic
linear curls in the same face metric. Because \(u=d_1v\),
\(P_N u=u\) exactly on every sufficiently large torus, not
merely asymptotically. Wick's connected quadratic trace for
one real color is \(8\operatorname{Tr}(P_N A P_N B P_N C)\).
With \(B=C=-4 uu^T\), sum over the three colors and multiply
the true factor 8 from (3). The coefficient is
\(3072\,\|u\|^2\,u^T A_\Delta u\).
This exact method avoids both a numerical Fourier integral and a
finite-box extrapolation of the sign. It is a fixed-source
witness that the cubic compensation cannot be dropped in
general at the \(\beta^4 H^3\) order. For this fixture it equals \(-12288\), as stated in (1).

**Scope.** The explicit fixture is not necessarily the
physical qpoly trajectory's chosen pair, the complete E14
combination, a signed near-zero energy block lower bound, or
surviving physical angular far sum. The coefficient is local
and only for the declared fixed endpoint and word. No angular,
rational-read, all-AP or D10 completion follows.

[patch]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_patch_limit_dec12.md
