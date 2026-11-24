# Exact finite positive atoms and a retained logarithmic gauge tail

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note localizes the actual all-depth positive gauge reference of
[positive_compact_reference.md](../../stage40_20261124/reference/positive_compact_reference.md).
The infinite covariant square is replaced by an exact sum of individually
nonnegative finite-support atoms and a fixed Wilson reserve. Every integer
displacement and its winding path remains. A further length split keeps
the complete discarded-from-the-reference tail as an interaction; it does
not discard it from the physical density.

## 1. Uniform coefficient inputs and a fixed finite core

Retain the reference theorem's constants
\(\alpha=(2/\pi)^{12}\), \(M_K\), and \(\sigma_+>0\), and put
\[
 c=\frac\alpha{722},\qquad
 A=\sqrt{M_K+c},\qquad
 a_z=\left(\sqrt{K_{j,\mu\nu}-c}\right)(z).
 \tag{1}
\]
The orientation and depth are fixed in each use of these coefficients.
They satisfy \(a_z\in\mathbb R\) and \(|a_z|\le A e^{-\sigma_+|z|_1}\)
uniformly in both. Define the following explicit bounds on their absolute
sum and its far tail:
\[
 M=A\left(\frac{1+e^{-\sigma_+}}{1-e^{-\sigma_+}}\right)^4,
 \qquad
 M_N^{\mathrm{tail}}\le
 A e^{-\sigma_+N/2}
       \left(\frac{1+e^{-\sigma_+/2}}{1-e^{-\sigma_+/2}}\right)^4.
 \tag{2}
\]
The second bound follows term by term from
\(e^{-\sigma_+|z|_1}\le e^{-\sigma_+N/2}e^{-\sigma_+|z|_1/2}\)
for \(|z|_1>N\), followed by the exact four geometric sums.

Choose a single depth-independent integer
\[
 N\ge\max\left\{1,
 \left\lceil\frac2{\sigma_+}
 \log\!\left[
 \frac{8MA}{c}
 \left(\frac{1+e^{-\sigma_+/2}}{1-e^{-\sigma_+/2}}\right)^4
 \right]\right\rceil\right\}.
 \tag{3}
\]
Then \(M_N^{\mathrm{tail}}\le c/(8M)\). This integer is fixed before
the coupling, the volume, and the depth are chosen.

For the rest of the algebra, use the full real Hermitian transported
plaquette matrices
\[
 F_z=P_{x,z}f_{x+z,\mu\nu}P_{x,z}^{-1},\qquad
 \langle F,G\rangle=\tfrac14\operatorname{Tr}(FG),
 \qquad \|F\|_2^2=\tfrac14\operatorname{Tr}(F^2).
 \tag{4}
\]
The subscript in this norm only specifies this trace normalization.
Each integer displacement uses its original full path on the periodic
cover. No scalar coefficient is periodized before its transport.

## 2. The exact positive decomposition

Let the finite core consist of \(|z|_1\le N\). Expand the square of the
full sum by keeping its core square intact. For every unordered distinct
pair \(y,z\), with at least one index outside the core, use the exact
identity
\[
\begin{split}
 2a_ya_z\langle F_y,F_z\rangle
 ={}&|a_ya_z|\|F_y+\operatorname{sgn}(a_ya_z)F_z\|_2^2\\
 &-|a_ya_z|\bigl(\|F_y\|_2^2+\|F_z\|_2^2\bigr).
\end{split}
 \tag{5}
\]
Pairs with zero coefficient contribute zero and need no sign choice.
The tail diagonal terms are \(a_z^2\|F_z\|_2^2\ge0\).

Denote by
\[
 d_N=2\sum_{\substack{\{y,z\},\ y\ne z\\
                     |y|_1>N\ \mathrm{or}\ |z|_1>N}}
                        |a_ya_z|
 \tag{6}
\]
the total coefficient of the negative on-site contribution after summing
translated basepoints. This equality uses
\(\sum_x\|F_z\|_2^2=\sum_x\|f_x\|_2^2\), which is exact even for
winding paths: the transports cancel inside the trace and translation is
a bijection of the periodic sites. The complete absolute sum gives
\[
                    0\le d_N\le2M M_N^{\mathrm{tail}}\le c/4.
 \tag{7}
\]
All exchanges of sums are justified by (2).

Combining (5) with the original local term \(c\sum\|f\|_2^2\), the
positive gauge reference has exactly the following terms, for each
orientation and then summed over all basepoints:

- the local term \((c-d_N)\|f_x\|_2^2\);
- the finite core square \(\|\sum_{|z|_1\le N}a_zF_z\|_2^2\);
- every tail diagonal \(a_z^2\|F_z\|_2^2\);
- every positive pair square in the first line of (5);
- the original complete term \(2(1-\operatorname{Tr}W_x/2)^2\).

Every listed atom is nonnegative on every real compact field. Every atom
has finite connected support; the core atom uses the union of its finitely
many complete paths. Both the orientation dependence of \(d_N\) and every
tail label are retained. A tail diagonal may alternatively be translated
to its local plaquette because its entire transport has canceled exactly.

Using the exact SU(2) identity
\(\|f\|_2^2=2(1-w^2)\), with \(w=\operatorname{Tr}W/2\), extract
\[
\begin{split}
 (c-d_N)\|f\|_2^2+2(1-w)^2
 ={}&\frac c2\,4(1-w)
 +(c/2-d_N)\|f\|_2^2+2(1-c/2)(1-w)^2.
\end{split}
 \tag{8}
\]
All the remaining terms are nonnegative by (7). Hence the exact finite-atom
decomposition retains the explicit uniform reserve
\[
                         \frac c2 S_W(U).
 \tag{9}
\]
In particular, retaining the core, local terms, and any selection of the
positive pair atoms still preserves (9).

At depth zero, the only coefficient is \(a_0=\sqrt{1-c}\). There are no
tail pairs or tail diagonals, \(d_N=0\), and the exact reference remains
the original Wilson action on every compact field. No change is made to
the physical bare action.

## 3. Complete coefficient budgets for the positive atoms

The support of one pair square lies in its two full paths and two
plaquettes. Its path-word length is bounded by
\[
                         \ell(y,z)=2(|y|_1+|z|_1)+8.
 \tag{10}
\]
Expansion of \(\|F_y\pm F_z\|_2^2\) into normalized Wilson traces has
total absolute coefficient at most eight: the two diagonal squares cost
two each, and the complete mixed term costs four. The entire pair square
is nevertheless kept as one positive atom with its whole support.

For a support exponent \(a>0\) and fine component radius \(s>0\), require
\[
                         2a+3s<\sigma_+.
 \tag{11}
\]
Each complete Wilson word of length \(\ell\) has coefficient majorant
\(e^{3s\ell/2}\) at every compact real center. There are at most \(\ell\)
translated basepoints placing one specified root on its support. Counting
six orientations, and enlarging the unordered pair sum to the entire
ordered sum, gives the uniform rooted positive-pair coefficient bound
\[
 48A^2e^{8a+12s}
 \sum_{y,z\in\mathbb Z^4}
 [2(|y|_1+|z|_1)+8]
        e^{-(\sigma_+-2a-3s)(|y|_1+|z|_1)}.
 \tag{12}
\]
For \(0<q<1\), the lattice sum in (12) is exactly
\[
 T(q)=\frac{32q(1+q)^7}{(1-q)^9}
                    +8\left(\frac{1+q}{1-q}\right)^8,
 \qquad q=e^{-(\sigma_+-2a-3s)}.
 \tag{13}
\]
This follows by applying \(2q\,d/dq+8\) to the product of eight
one-dimensional geometric sums. It includes every winding label on the
infinite cover; periodic coincidences only decrease distinct support size.

The core support can be declared to be its connected fine-site box of size
\(V_N=(2N+3)^4\). Its complete rooted coefficient budget is at most
\[
                    12M^2V_N e^{aV_N+6sN+12s}.
 \tag{14}
\]
Indeed its absolute Wilson-word coefficient sum is at most \(2M^2\),
its words have length at most \(4N+8\), and the root has at most \(V_N\)
possible translated core anchors. The local terms and translated tail
diagonals together are bounded, for example, by
\[
                   [96(c+M^2)+384]e^{8a+12s}.
 \tag{15}
\]
These bounds are intentionally conservative and uniform in depth. Choosing
also \(aV_N\le1\) keeps the fixed core-support charge explicit.

## 4. A logarithmic positive reference and its entire retained tail

Keep every core and local atom. For the positive pair atoms, put in the
reference those with \(\ell(y,z)\le L\), and put all others into
\(S_{j,>L}^+\). This is the exact identity
\[
                       S_j^+=S_{j,\le L}^++S_{j,>L}^+.
 \tag{16}
\]
Both terms are sums of nonnegative atoms, and
\(S_{j,\le L}^+\ge(c/2)S_W\). No term is omitted.

Put \(m=\sigma_+-2a-3s>0\). For \(\ell(y,z)>L\), reserve half of
the coefficient decay to obtain from (12)
\[
 \boxed{\displaystyle
 \|S_{j,>L}^+\|_{a,s}^{\rm root}
 \le B_{\rm tail}\,e^{-m(L-8)/4},\qquad
 B_{\rm tail}=48A^2e^{8a+12s}T(e^{-m/2}).}
 \tag{17}
\]
The norm sums the complete absolute Taylor coefficients and every declared
support around every compact real center. It is therefore a global compact
coefficient envelope, not merely an endpoint-decay estimate.

For \(0<g\le1\), choose the explicit integer length
\[
 L(g)=\left\lceil\max\left\{
 4N+8,\quad 8+\frac4m\log\!\left(\frac{\max\{1,B_{\rm tail}\}}{g^8}\right)
                                      \right\}\right\rceil.
 \tag{18}
\]
Then the exact interaction remainder satisfies
\[
                 \boxed{\|S_{j,>L(g)}^+/g^2\|_{a,s}^{\rm root}\le g^6.}
 \tag{19}
\]
The density factorization is literally
\[
 e^{-S_j^+/g^2+V_j}
       =e^{-S_{j,\le L(g)}^+/g^2+V_j-S_{j,>L(g)}^+/g^2}.
 \tag{20}
\]
All original Majorana and source factors multiply both sides unchanged.
The minus sign of the retained tail is fixed by this equality.

The full physical flat Hessian remains the actual repeated Hessian
\(H_j\). The finite reference in (16) has Hessian
\(H_j-H_{j,>L}\), where the tail Hessian is positive at a flat field.
It is not called the full repeated Hessian. Its missing quadratic
contribution remains in (20), and may be kept as an exact small activity
or incorporated by the proved Gaussian perturbation identity.

## 5. Finite collars and suppression against their growth

Every retained atom has fine range at most \(L(g)+2\); the fixed core
also has this range by (18). With a conservative coarse radius
\(r(g)=L(g)+3\), a complete collar of a bad set has at most
\[
                   (2r(g)+1)^4|D|
 \tag{21}
\]
cells. Joining bad cells at maximum-coordinate distance at most
\(2r(g)\) gives a graph of degree at most
\[
                         (4r(g)+1)^4-1.
 \tag{22}
\]
The original spanning-walk count gives at most the square of this degree
to the power \(|D|-1\). These are explicit finite geometry costs; no
infinite-range atom is deleted by a finite collar.

Equation (18) gives an explicit bound \(r(g)\le A_0+A_1\log(1/g)\),
where one sufficient choice is
\[
 A_0=4N+12+\frac4m\log\max\{1,B_{\rm tail}\},
                         \qquad A_1=32/m.
 \tag{23}
\]
Thus any fixed determinant, support, or animal charge per collar cell is
bounded by an explicit constant times
\((1+\log(1/g))^4|D|\). The compact confinement supplies a strictly
positive multiple of \(g^{-1/4}|D|\), so this polynomial logarithmic
cost can be paid at an explicit positive coupling.

For example, for any specified positive constants \(b,C\), put
\(t=\log(1/g)\) and choose
\[
 t\ge\max\left\{1,
       8\log\max\left\{1,\frac{3145728C}{b}\right\}\right\}.
 \tag{24}
\]
Indeed \((1+t)^4\le16t^4\) for \(t\ge1\), and the fourth term of
the positive exponential series gives
\(e^{t/8}\ge t^4/(8^4\,4!)=t^4/98304\). Therefore
\[
 C(1+t)^4\le1572864C e^{t/8}
                              \le\frac b2 e^{t/4}.
 \tag{25}
\]
The second inequality is exactly (24). Thus the full expression
\(\exp[-b g^{-1/4}+C(1+\log(1/g))^4]\) is at most
\(\exp[-b g^{-1/4}/2]\) on that explicit positive domain.
For a final activity application the actual \(C\) must first include
every source, determinant and spatial count.

## 6. Scope

The theorem supplies a concrete uniform-in-depth positive finite-atom
reference and an exact globally small tail. It supplies the finite
geometry that was missing from an unsplit infinite square. The original
free family, every winding, and the bare Wilson action are retained.

Curved relative centering, complete source integration, the admissible
mixed good/rough input class, and its scale accounting remain separate
steps. In particular (20) does not prove that an actual previous-scale
output belongs to that class. That is the distinct output-to-input
obligation, not a consequence of the reference construction.
