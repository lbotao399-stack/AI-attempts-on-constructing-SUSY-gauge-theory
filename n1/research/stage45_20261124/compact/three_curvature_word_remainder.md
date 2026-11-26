# Exact three-curvature remainders with complete ordered coefficients

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

The following is a nonlinear algebraic input to C15. It retains the
entire compact word after three explicitly marked curvature factors.
There is no infinite Taylor series in independently varied plaquette
curvatures. Such a series would in general lose exponential locality:
a filling can have area quadratic in the original word length.

## 1. An exact ordered identity

For an ordered list of matrices \(U_1,\ldots,U_m\), put \(F_i=U_i-I\).
Expansion only until the third selected nonidentity factor gives
\[
\begin{split}
 U_1\cdots U_m
 ={}&I+\sum_iF_i+\sum_{i<j}F_iF_j\\
 &+\sum_{i<j<k}F_iF_jF_k\,U_{k+1}\cdots U_m .
\end{split}
 \tag{1}
\]
Every original ordered term occurs exactly once: select its first
three nonidentity positions, if it has at least three, and leave all
later choices in the complete suffix. Equation (1) is a finite
noncommutative polynomial identity. It does not assume commutation.
The suffix is unitary when every original matrix is unitary.

## 2. Exact removal of a word's quadratic tangent term

Fix a finite connected lattice graph, one root, and a spanning tree of
that graph. The actual tree transports identify every non-tree edge
with a based holonomy \(C_e\). These are independent SU(2) matrices in
the graph tree coordinates. The tree transformation is an exact gauge
change; no original field or orbit integration is omitted.

A closed Wilson word becomes an ordered word
\[
                  W=C_{e_1}^{\varepsilon_1}\cdots
                         C_{e_m}^{\varepsilon_m},
       \qquad \varepsilon_i\in\{1,-1\}.
 \tag{2}
\]
Its number of remaining occurrences is at most the original edge
length. Define in this calculation
\[
 w_e=\tfrac12\operatorname{Tr}C_e,\qquad
 s_e=\frac{C_e-C_e^{-1}}{2i}.
 \tag{3}
\]
The matrices \(s_e\) are traceless Hermitian on real compact fields.
All based matrices transform by the same root conjugation.
The exact SU(2) identities are
\[
\begin{split}
 C_e^\varepsilon-I&=(w_e-1)I+i\varepsilon s_e,\\
 \operatorname{Tr}s_e&=0,\qquad
 \operatorname{Tr}(s_e^2)=2(1-w_e^2),\\
 w_e-1&=-\tfrac14\operatorname{Tr}
                    [(C_e-I)(C_e^{-1}-I)].
\end{split}
 \tag{4}
\]

Apply (1) to the complete word (2). Taking its real normalized trace
and using (4) gives the exact identity
\[
\begin{split}
 1-\tfrac12\operatorname{Re}\operatorname{Tr}W
 -\tfrac14\operatorname{Tr}
            \left(\sum_{i=1}^m\varepsilon_i s_{e_i}\right)^2
 ={}&\tfrac12\sum_i(w_{e_i}-1)^2
       -\sum_{i<j}(w_{e_i}-1)(w_{e_j}-1)\\
 &-\tfrac12\operatorname{Re}\operatorname{Tr}
   \sum_{i<j<k}
     (C_{e_i}^{\varepsilon_i}-I)
     (C_{e_j}^{\varepsilon_j}-I)
     (C_{e_k}^{\varepsilon_k}-I)
       C_{e_{k+1}}^{\varepsilon_{k+1}}\cdots C_{e_m}^{\varepsilon_m}.
\end{split}
 \tag{5}
\]
The first line on the right has four complete holonomy chords, by the
last identity in (4). The second line has three, with the full suffix
unchanged. In particular it retains every higher degree.

The real trace notation specifies its value on real compact fields.
Its complex continuation is the corresponding finite holomorphic
trace combination, with every inverse word retained. No real-part
operation acts on a complex coordinate.

The displayed quadratic expression has exactly the Hessian of the
original word at the identity graph connection. Indeed
\(C_e=\exp(iu_e\cdot\sigma/2)\) gives
\(s_e=(u_e\cdot\sigma)/2\) at first order, and hence both quadratic
Taylor terms are
\[
                  \tfrac18
                       \left|\sum_i\varepsilon_i u_{e_i}\right|^2.
 \tag{6}
\]
This calculation only identifies the Hessian; equation (5) is exact
on the full compact graph.

On real compact fields, fold one of the four chords in the first
line of (5) into its coefficient, using its norm at most two.
The sum of the resulting three-mark coefficient bounds is at most
\[
               \binom m3+\frac{m^2}{4}\le m^3.
 \tag{7}
\]
For example the diagonal radial term costs \(1/4\) after this folding,
and each unordered radial pair costs \(1/2\). The matrices in a retained
coefficient are products of complete original holonomies; the folded
chord has coefficient bound two. This is a separate coefficient
envelope before any integration.

## 3. When quadratic cancellation is actually justified

Let a finite or absolutely summable linear combination of real Wilson
words use the same finite connected graph and its same tree coordinates.
Suppose its constant and full Hessian at the identity graph connection
vanish. For each word, its signed occurrence count in the based
variable \(C_e\) is the integer \(n_e=\sum_{i:e_i=e}\varepsilon_i\).
By independence of all graph chord tangent variables, vanishing of
the full Hessian says exactly that every coefficient of
\[
                         \sum_{e,f}n_en_f\,u_e\cdot u_f
 \tag{8}
\]
vanishes after summing the word coefficients. The same numerical
matrix therefore cancels
\[
                         \sum_{e,f}n_en_f
                                  \operatorname{Tr}(s_es_f)
 \tag{9}
\]
identically on every compact field. Thus (5), summed with the original
word coefficients, is a complete three-holonomy-chord representation
of that zero-Hessian function.

This assertion requires the full Hessian and one common graph
coordinate system. It does not replace a full Hessian by a constant
field, one-axis, or selected momentum test. Nor does a cancellation
between unrelated support graphs automatically become an atomwise
cancellation. In a renormalization argument the actual regrouping or
the exact add-and-subtract quadratic functional must be specified.

## 4. Contractible based holonomies and elementary plaquette chords

Consider a based lattice word of edge length \(n\) whose total
displacement on the integer cover is zero. Reorder neighboring steps
with distinct axes until the axes are in a fixed order, preserving
the order within each axis, and cancel adjacent inverse steps.
There are at most \(n(n-1)/2\) neighboring interchanges. Every
intermediate word has length at most \(n\).

If \(W_{i-1}\) and \(W_i\) are the complete holonomies before and after
one interchange, then
\[
 W_{i-1}W_i^{-1}=P_iW_{p_i}^{\varepsilon_i}P_i^{-1},
 \tag{10}
\]
where \(p_i\) is one actual elementary plaquette and the prefix
transport \(P_i\) has length at most \(n\).
This follows by canceling the identical complete suffix. Consequently
\[
 W_0=\prod_i(P_iW_{p_i}^{\varepsilon_i}P_i^{-1}),\qquad
 \prod_{i>k}(P_iW_{p_i}^{\varepsilon_i}P_i^{-1})=W_k.
 \tag{11}
\]
The second equality is crucial. The whole suffix of a filling is an
intermediate boundary word of length at most \(n\); it is not bounded
as a product of \(n^2\) independent plaquettes.

In particular the first-order telescoping identity is
\[
                 W_0-I
     =\sum_iP_i(W_{p_i}^{\varepsilon_i}-I)P_i^{-1}W_i .
 \tag{12}
\]
It has at most \(n(n-1)/2\) terms. Every term contains one elementary
curvature chord and complete unitary transports of total length at
most \(3n\), in addition to the four-edge marked plaquette.
Applying (1) instead to the factors in (11) leaves three explicit
plaquette chords, at most a sixth-degree polynomial in \(n\) choices
of marks, and coefficient words of length at most \(7n\).
All their supports are connected to the original base.

The same estimates apply with winding paths on a torus whenever the
word has zero total displacement on the cover; the paths are not
shortened modulo the period. A word with nonzero winding is not
filled by this argument. Its exact holonomy and any long-support
charge must be retained separately.

## 5. A complete local coefficient bound

Suppose the common graph in section 2 has \(v\) vertices and the
original word has length \(\ell\). Each based chord word has length
at most \(2v-1\). When these marked chord words are contractible on
the cover, apply (12) to each of the three marks in (5).
There are at most \(2v^2\) plaquette choices per mark. Including (7),
one safe bound on the sum of all coefficient envelopes is
\[
                         32\,\ell^3(v+1)^6.
 \tag{13}
\]
Every coefficient and all three marked plaquettes can be assigned
their complete connected word support of length at most
\[
                              32(v+\ell+1).
 \tag{14}
\]
To check this deliberately generous constant, each marked expansion
uses three copies of a chord-length bound at most \(2v\), and its
plaquette; there are three marked expansions. The unexpanded original
suffix reduces to the original suffix with at most two tree paths,
of length at most \(\ell+2v\). Any folded fourth chord has length at
most \(2v\). Their sum is bounded by (14).

At independent complex relative-link Pauli radius \(s\), every
unmarked coefficient word of length \(n\) has complete coefficient
majorant \(e^{3sn/2}\). Therefore (13)--(14) give the complete
three-mark coefficient bound at connected-support exponent \(a\):
\[
 32\,\ell^3(v+1)^6
       \exp[(32a+48s)(v+\ell+1)].
 \tag{15}
\]
Every original Taylor degree remains inside these coefficient words.
Thus an initial exponential budget in \(v+\ell+1\), with exponent
strictly larger than \(32a+48s\), pays the polynomial multiplicity
in (15) by an explicit finite exponential-series moment. A budget
only in \(\ell\) gives this conclusion only after a separate bound
\(v\le c\ell\) for the declared common graphs, with the corresponding
rescaling of the exponent. Enlarging the common graph without paying
for its vertices is not justified.
There is no exponential of a filling area.

## 6. Remaining C15 application

The three marked elementary curvatures are the factors that can gain
one power of \(L^{-2}\) each from a grouped conditional mean. Four
spacetime dimensions then give the scalar gain \(L^4L^{-6}=L^{-2}\).
Applying that observation to the full actual classical step still
requires the complete nonlinear mean bound, the declared quadratic
regrouping, the noncontractible-word treatment, and the corresponding
normalized compact rough-history estimates. None is inferred solely
from the exact identities above.
