# A coupling-scaled global envelope for the complete compact component

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, coordinating agent.**
**Task:** `stage45-complete-interface-20261124`, bounded [Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74), under parent [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
**Input:** `a573a6a4aab8412655530317e6e4fae2dac7e617`.
**Route:** Wilson–Majorana; C15 interface, with the complete C12 component
as a proved input. No milestone completion is claimed.

The fixed global interaction cap in the accepted compact component can
be replaced by a precisely bounded term of order \(g^{-2}\), together
with a logarithmically growing term. The complete GOOD analytic norm
and every original field/source condition remain hypotheses. The
conclusion retains the original physical integral, all compact fields,
the complete Majorana polynomial, and all coincident contacts.

The sole analytic source used below is
[uniform_interacting_compact_component.md](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md),
in particular equations (12)–(14), (26)–(27), (33)–(52), and the final
parameter reductions (56)–(57). Its proof is pinned by
`060bbb817a775fdffec43e2393f6dc53f626bba1`; the source file has identical
bytes at the input above.

## 1. Hypotheses and parameter order

Use the original meanings of \(g,h,r,a,p,q,\sigma,u_0,A_f,
\epsilon_{\mathrm P},B_{\mathrm{guard}}\), the original filled-support
convention, and the original fine and external radii. In particular,

\[
 h_{\mathrm{fine}}
 =1+\sqrt{2\Lambda}+\Lambda(432\sqrt3+1),
 \qquad
 b_R=\frac{hr^2}{2\pi^2}.
 \tag{1}
\]

First make **all** original choices and reductions of the positive
GOOD angle \(r\), including those required to retain the opposite
stabilizing Majorana quadratic. Only afterward choose the following
three nonnegative envelope bounds. Here \(B_0\ge1\) is the fixed part,
\(B_2\) is the coefficient of \(g^{-2}\), and \(B_{\log}\) is the
coefficient of the displayed fourth power of the logarithm. Require

\[
 0\le B_2<\frac{b_R}{81}
             =\frac{hr^2}{162\pi^2},
 \qquad B_{\log}\ge0.
 \tag{2}
\]

For every \(0<g\le1/4\), the actual complete input interaction must
obey the same GOOD joint Taylor/exterior norm as the source theorem:

\[
 \|V_g\|_{\mathrm{GOOD},\,1024a,\,h_{\mathrm{fine}}}
       \le\epsilon_V\le\frac{\epsilon_{\mathrm P}}{27}.
 \tag{3}
\]

The notation in (3) only names the original norm, including all its
original coarse and source radii; it introduces no replacement norm.
On the full original compact cycle and its actual guarded contour
neighborhood, replace the fixed global cap by

\[
 \|V_g\|_{\mathrm{global},\,1024a,\,h_{\mathrm{fine}}}
 \le B_0+\frac{B_2}{g^2}
                +B_{\log}\bigl(1+\log(1/g)\bigr)^4.
 \tag{4}
\]

As in the source theorem, (4) sums the separate canonical coefficient
envelopes before integration. It includes scalar coefficients, every
fine and external fermion degree, all original sources, and full
connected supports. The dependence of \(V_g\) on \(g\) is allowed;
the three bounds and all reference constants are independent of volume,
depth and \(g\). No cancellation between canonical coefficients is used
to meet (4). Equations (3) and (4) are separate requirements.

Denote the remaining rare-field coefficient by

\[
 b_R^{\mathrm{rem}}=b_R-81B_2>0.
 \tag{5}
\]

The superscript records subtraction of the paid global coefficient;
it does not change the gauge reference or its Hessian.

## 2. Exact modification of the strong charge

For a bad-cell set \(D\), the complete interaction factors meeting it
are assigned by their full original supports. Each coarse bad cell
contains 81 fine anchors. The ordered exponential estimate used in
the source theorem therefore gives, exactly with the new cap,

\[
 \exp\!\left\{
 81\left[B_{\mathrm{guard}}+B_0+1
          +\frac{B_2}{g^2}
          +B_{\log}(1+\log(1/g))^4\right]|D|
 \right\}.
 \tag{6}
\]

The original compact charge supplies
\(\exp[-b_R|D|/g^2]\). Multiplying it by (6) leaves

\[
 \exp\!\left\{
 \left[81(B_{\mathrm{guard}}+B_0+1)
       +81B_{\log}(1+\log(1/g))^4
       -\frac{b_R^{\mathrm{rem}}}{g^2}\right]|D|
 \right\}.
 \tag{7}
\]

This is the only change in the strong-input calculation. The input
interaction is not moved into the Hessian, the fine Majorana reference,
or the weak diagonal precision matrices. Thus the positive cut gap,
the original strong rank \(732v_{\mathrm{col}}(g)|D|\), the weak
precision reserve, and every covariance constant are unchanged.
The full strong interaction polynomial stays inside its charged
ordered exponential; a scalar or low-degree truncation is not used.

Retain the source definitions of \(v_{\mathrm{col}}(g)\),
\(\Delta(g)\), \(C_{\mathrm{col}}\), and \(S_{256a}\). Define
\(C_0^{(0)}\) by the original \(C_0\) with \(B_V=B_0\):

\[
 C_0^{(0)}=244\log\!\left(\frac{\pi^3}{2\sqrt2}\right)
                  +81(B_{\mathrm{guard}}+B_0+1).
 \tag{8}
\]

The new single-core charge and the complete rooted bad-component
sum consequently are

\[
 \begin{split}
 q_R^{\mathrm{new}}(g)
 &=\exp\!\left[C_0^{(0)}+C_{\mathrm{col}}v_{\mathrm{col}}(g)
       +81B_{\log}(1+\log(1/g))^4
       -\frac{b_R^{\mathrm{rem}}}{g^2}\right],\\
 R_{\mathrm{bad}}^{\mathrm{new}}(g)
 &\le S_{256a}\frac{q_R^{\mathrm{new}}(g)}
                         {1-\Delta(g)^2q_R^{\mathrm{new}}(g)}.
 \end{split}
 \tag{9}
\]

All original collar overlap constraints, complete support sums,
winding sectors and Haar normalizations are retained in (9).

## 3. Explicit positive coupling interval

Use the source's \(L_0,L_1,A_{\mathrm{col}},V_{\mathrm{col}}\) and
\(D_{\mathrm{col}}\). Let \(C_R^{(0)}\) mean its equation (39) with
\(C_0=C_0^{(0)}\); then put

\[
 \begin{split}
 C_R^{\mathrm{new}}
 &=C_R^{(0)}+81B_{\log}\\
 &=C_0^{(0)}+C_{\mathrm{col}}V_{\mathrm{col}}
       +2\log D_{\mathrm{col}}+8
       +\log(18S_{256a}/\epsilon_{\mathrm P})+81B_{\log}.
 \end{split}
 \tag{10}
\]

For \(t=\log(1/g)\ge1\), the original collar bounds give

\[
 v_{\mathrm{col}}(g)\le V_{\mathrm{col}}(1+t)^4,
 \qquad \Delta(g)\le D_{\mathrm{col}}(1+t)^4.
 \tag{11}
\]

Since \(\log(1+t)\le t\le(1+t)^4\), equations (9)–(11) imply

\[
 \log\!\left[
 \Delta(g)^2q_R^{\mathrm{new}}(g)
          \frac{18S_{256a}}{\epsilon_{\mathrm P}}
 \right]
 \le C_R^{\mathrm{new}}(1+t)^4
                         -b_R^{\mathrm{rem}}e^{2t}.
 \tag{12}
\]

For \(t\ge1\), the exponential series proves, without an asymptotic
replacement,

\[
 (1+t)^4\le16t^4\le384e^t.
 \tag{13}
\]

Thus the sufficient new threshold is

\[
 g_R^{\mathrm{new}}
 =\exp\!\left[-\max\left\{1,
        \log\max\left\{1,
                \frac{768C_R^{\mathrm{new}}}{b_R^{\mathrm{rem}}}
                       \right\}\right\}\right].
 \tag{14}
\]

If \(0<g\le g_R^{\mathrm{new}}\), equations (12)–(14) yield

\[
 \Delta(g)^2q_R^{\mathrm{new}}(g)
          \frac{18S_{256a}}{\epsilon_{\mathrm P}}
 \le \exp\!\left[-\frac{b_R^{\mathrm{rem}}}{2g^2}\right].
 \tag{15}
\]

In particular the geometric denominator in (9) is at least (1/2),
and

\[
 R_{\mathrm{bad}}^{\mathrm{new}}(g)
 \le\frac{\epsilon_{\mathrm P}}9
                   \exp\!\left[-\frac{b_R^{\mathrm{rem}}}{2g^2}\right].
 \tag{16}
\]

The full sufficient coupling interval is the source's equation (45)
with only \(g_R\) replaced:

\[
 \begin{split}
0<g\le\min\bigg\{&\frac14,\ g_R^{\mathrm{new}},\\
 &(\epsilon_{\mathrm P}/27)^{1/6},\\
 &
 \left[\frac{\delta_0r^2}
 {16p\log(27e^{20736a}2^{366/p}/\epsilon_{\mathrm P})}\right]^{1/2}
                         \bigg\}.
 \end{split}
 \tag{17}
\]

Every denominator and endpoint is positive. The new global cap is
therefore compatible with a nonempty coupling interval independent of
the cutoff volume and blocking depth.

## 4. Complete source conclusion

Hypothesis (3) leaves the GOOD input primitive budget unchanged. All
other eight primitive estimates are unchanged except (16), which is
at most \(\epsilon_{\mathrm P}/9\). Hence the complete primitive sum
is still at most \(\epsilon_{\mathrm P}\).

The two exact support-overlap groupings, the full Majorana forest,
and the final connected logarithm consequently use the original
functions and constants. Their variation costs remain

\[
 4\,(4A_f)\,4=64A_f,
 \qquad \frac{\sigma}{2u_0}.
 \tag{18}
\]

Combining (16) and (18) proves, in the original complete joint
coarse Taylor, retained Majorana, original-source and support norm,

\[
 \begin{split}
 \|W_{\mathrm{full}}-W_{\mathrm{GOOD}}\|_{\sigma/2}
 &\le\frac{32\sigma A_f\epsilon_{\mathrm P}}{9u_0}
          \exp\!\left[-\frac{b_R-81B_2}{2g^2}\right]\\
 &\le\frac{4\sigma}{9}
          \exp\!\left[-\frac{hr^2/(2\pi^2)-81B_2}{2g^2}\right].
 \end{split}
 \tag{19}
\]

The normalized logarithm includes its empty source coefficient.
Every retained coefficient and every saturation/contact term is
present. Its exact exponentiated full-to-GOOD density identity holds
on the same branch as in the source theorem. No physical Pfaffian
is divided out during the forest estimate.

A convenient explicit half-reserve specialization is

\[
 B_2\le\frac{hr^2}{324\pi^2},\qquad
 \|W_{\mathrm{full}}-W_{\mathrm{GOOD}}\|_{\sigma/2}
 \le\frac{4\sigma}{9}
                    e^{-hr^2/(8\pi^2g^2)}.
 \tag{20}
\]

The threshold (2) is the exact positivity condition for this particular
charged majorant. Failure of (2) means that this proof no longer yields
rare suppression; it is not a nonexistence result for the physical
integral.

## 5. What this does and does not settle for C15

For an actual next-step input, the globally paid part can now grow as
specified in (4). Thus a sufficiently small complete rough contribution
divided by \(g^2\) is not excluded merely by the older fixed global cap.
The result retains higher fermion degrees as well as scalar terms.
It does not require a sign for the globally paid interaction.

There is a separate obstruction on the unchanged GOOD domain. If a
fixed nonzero analytic classical compensator is denoted by \(R\), then
homogeneity of the actual coefficient norm gives exactly

\[
 \|R/g^2\|_{\mathrm{GOOD}}
             =g^{-2}\|R\|_{\mathrm{GOOD}}.
 \tag{21}
\]

If \(\|R\|_{\mathrm{GOOD}}>0\), equation (3) fails for every
\(g^2<\|R\|_{\mathrm{GOOD}}/\epsilon_V\) when
\(\epsilon_V>0\), and for every \(g>0\) when
\(\epsilon_V=0\). A finite number of matched Taylor channels does not
alter (21). Therefore (19) is **not** admission of a generic full
classical reference mismatch. Its GOOD part still needs exact
reference matching, an independently proved coefficient-energy
treatment, or a separately verified \(g\)-dependent bound (3).

The theorem also does not transport retained fermion radius two to
the next \(h_{\mathrm{fine}}\), construct an interacting mass root,
or prove a physical absolute-to-signed normalization bound. Those
remain the independent C15, B08 and C14 obligations. The frozen
milestone criteria and current score are unchanged.

## 6. Verification scope

The proof above is an analytic substitution in the explicitly stated
strong-input bound, followed by the complete original overlap and
forest argument. Its infinite-volume/depth uniformity uses the
unchanged proved component constants. It makes no appeal to a finite
matrix experiment or a fitted numerical exponent.

The separately attributed review in
[coupling_scaled_envelope_review.md](../reviews/coupling_scaled_envelope_review.md)
checks parameter order, every changed term and the GOOD-domain
limitation. AI review is not external human refereeing or formal
verification.
