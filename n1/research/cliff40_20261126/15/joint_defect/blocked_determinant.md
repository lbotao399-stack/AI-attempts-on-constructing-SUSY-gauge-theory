# The complete blocked Majorana determinant and its two marked responses

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`susy_cancellation` agent, with the all-compact chiral pairing identified
jointly with the parent agent. 26 November 2026, Asia/Shanghai.
Issue #149, Cliff40-15; Wilson–Majorana, bounded contribution to unchanged
C15. Input main `aac65b7e7e20d09d761487254c62fb962c06301c`.

## 1. Relation to the existing result

The complete noncommuting Wilson square is an inherited algebraic input,
not a new result claimed here. The proof below is self-contained after
the pinned bare-block estimates. It treats the **actual bare fine fluctuation operator**
with its gauge-dependent averaging term. Its determinant expansion
converges uniformly on every real compact gauge field in the stated
mass interval, and its one- and two-mark formulas retain the derivatives
of that averaging term. No flat-field or small-curvature assumption is
made in the main theorem.

The result pairs the two chiral signs of the nonnormal part of the
Majorana square. The comparison operator still contains the full
non-Abelian spin curvature. It is not the Wilson gauge Hessian, and the
result does not claim full boson–fermion cancellation or an interacting
renormalization group closure theorem.

## 2. Inputs and complete operators

Use the centered, shortest-path average `Q` of N15, its thermal signs,
the physical kernel parameter one, and all four spin coordinates and
three adjoint colors. The relevant inherited all-field estimate is

\[
\|\psi\|^2\leq\|Q\psi\|^2+54\langle\psi,W\psi\rangle,
\qquad \|Q\|\leq1,\qquad 0\leq W\leq8I.
\tag{1}
\]

Here `W` is the complete Wilson term and
\(\nabla_\mu^c=(T_\mu-T_\mu^\dagger)/2\) is the source's central
covariant derivative. Equation (1) is N15 Q4 and the proof in
`w2_fermion_block/uniform_block/gap_decay_and_calendar.md`, equations
(1)–(5), at `2e390def809a24cfd56b12b5516429b48633099e`.
It applies to the raw averaged-path block; no polar replacement is made.

For this proof only, write the actual operator as its Hermitian and
anti-Hermitian parts:

\[
L_{\rm op}=D_W(m)+Q^\dagger Q=B+G,\qquad
B=m+W+Q^\dagger Q,\qquad
G=\sum_{\mu=0}^3\gamma_\mu\nabla_\mu^c.
\tag{2}
\]

The proof-local `B` in (2) is not N15's charge matrix combination
\(C\gamma_5\). Thus \(B^\dagger=B\), \(G^\dagger=-G\), and (1) gives the operator
interval

\[
bI\leq B\leq MI,
\qquad b=m+\frac1{54},\qquad M=m+9.
\tag{3}
\]

The letters `b` and `M` in (3) are spectral endpoints, not N15's kernel
parameter, which is already fixed to one. Assume \(|m|\leq1/108\),
so \(b\geq1/108>0\). Define the two complete Hermitian operators

\[
A=B^2-G^2=\frac{L_{\rm op}^\dagger L_{\rm op}
                     +L_{\rm op}L_{\rm op}^\dagger}{2},
\qquad E=[B,G].
\tag{4}
\]

Both products in the average in (4) are retained. In particular
\(A=B^2+G^\dagger G\geq b^2I\), and

\[
L_{\rm op}^\dagger L_{\rm op}=A+E,\qquad
L_{\rm op}L_{\rm op}^\dagger=A-E.
\tag{5}
\]

The non-Abelian term
\(-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu
[\nabla_\mu^c,\nabla_\nu^c]\) is part of `A`; it has not been
discarded or bounded separately. The term
\(\sum_\mu\gamma_\mu[Q^\dagger Q,\nabla_\mu^c]\) is part of `E`
and need not vanish even at flat links.

## 3. Uniform relative bound with no curvature restriction

The following estimate holds for **any** positive Hermitian `B` with
spectrum in \([b,M]\) and any anti-Hermitian `G`:

\[
-\frac{M-b}{M+b}(B^2-G^2)
\leq[B,G]\leq
\frac{M-b}{M+b}(B^2-G^2).
\tag{6}
\]

For completeness, let `v` be a unit vector, set
\(a=\langle v,Bv\rangle\),
\(s=\|Bv\|^2\), and \(t=\|Gv\|^2\).
The real part of \(\langle v,Gv\rangle\) vanishes, so

\[
\begin{aligned}
|\langle v,[B,G]v\rangle|
&=2|\operatorname{Re}\langle(B-a)v,Gv\rangle|\\
&\leq2\sqrt{s-a^2}\sqrt t\\
&\leq\sqrt{1-a^2/s}\,(s+t).
\end{aligned}
\tag{7}
\]

The scalar polynomial \((B-b)(M-B)\) is nonnegative. Hence
\(s\leq(M+b)a-Mb\), while

\[
\frac{a^2}{(M+b)a-Mb}
-\frac{4Mb}{(M+b)^2}
=\frac{((M+b)a-2Mb)^2}
 {(M+b)^2((M+b)a-Mb)}\geq0.
\tag{8}
\]

Equations (7)–(8) prove (6), including its endpoints. No commutativity
of `B` and `G` was used.

The Hermitian dimensionless relative operator is
\(X=A^{-1/2}EA^{-1/2}\). With (3),

\[
\|X\|\leq q=\frac{485}{487+108m}
\leq\frac{485}{486}<1.
\tag{9}
\]

Every constant in (9) is independent of lattice volume, compact link
field, temporal seam position and flat holonomy. It concerns one bare
step. An effective operator from a subsequent integration has to supply
its own version of (3).

The coefficient in (6) cannot be improved under those hypotheses alone.
An auxiliary full-spin/full-color example is
\[
B=I_4\otimes I_3\otimes
 \begin{pmatrix}1&0\\0&4\end{pmatrix},\qquad
G=\gamma_1\otimes I_3\otimes
 \begin{pmatrix}0&2\\-2&0\end{pmatrix}.
\tag{9a}
\]
Here \(A=I_4\otimes I_3\otimes\operatorname{diag}(5,20)\),
\(X^2=(9/25)I_{24}\), and \(q=3/5\) is attained. Its normalized
positive Pfaffian is \(262144\); the comparator is \(1000000\),
and their ratio is \((16/25)^3=4096/15625\). This is an algebraic
sharpness control, not an admitted lattice or a substituted gauge law.

## 4. Exact chiral pairing of the determinant

The unchanged Euclidean \(\gamma_5\) commutes with `B` and anticommutes
with `G`, because `Q` and `W` are spin independent. Consequently

\[
\gamma_5A\gamma_5=A,\qquad
\gamma_5E\gamma_5=-E,\qquad
\gamma_5X\gamma_5=-X.
\tag{10}
\]

All odd complete traces \(\operatorname{Tr}X^{2r+1}\) vanish.
The trace here includes every fine site, spin and color.

The relative contribution to the Majorana effective action, compared
with the positive operator `A`, is

\[
\begin{aligned}
-\frac14\operatorname{Tr}\log(A+E)
+\frac14\operatorname{Tr}\log A
&=-\frac14\operatorname{Tr}\log(I+X)\\
&=-\frac18\operatorname{Tr}\log(I-X^2)\\
&=\frac18\sum_{r=1}^{\infty}\frac{\operatorname{Tr}X^{2r}}r.
\end{aligned}
\tag{11}
\]

The first equality uses determinants, not a commutative logarithm rule.
The second follows by conjugating with \(\gamma_5\) and then using the
commuting factors \(I+X\) and \(I-X\). Equation (9) makes the displayed
series absolutely convergent in every finite volume with a uniform
ratio. In particular,

\[
\frac18\operatorname{Tr}X^2
\leq -\frac14\operatorname{Tr}\log(I+X)
\leq\frac{\operatorname{Tr}X^2}{8(1-q^2)}.
\tag{12}
\]

The tail after `r=n` is bounded by

\[
\frac{\operatorname{Tr}X^2\,q^{2n}}
 {8(n+1)(1-q^2)}.
\tag{13}
\]

The complete logarithm is extensive. Since the fine spin/color/site
dimension is \(12V\), \(\operatorname{Tr}X^2\leq12Vq^2\).
Consequently its tail **per fine site** is at most
\[
\frac{3q^{2n+2}}{2(n+1)(1-q^2)}.
\tag{13a}
\]
The convergence ratio and this per-site bound are volume independent;
no volume-independent absolute bound on the total logarithm is claimed.

On the whole mass window one may use the exact constants

\[
\frac1{1-q^2}\leq\frac{236196}{971},\qquad
\frac1{8(1-q^2)}\leq\frac{59049}{1942}.
\tag{14}
\]

The square in (5) also fixes the Pfaffian magnitude. For the inherited
charge pairing `C`, \(CL_{\rm op}\) is skew. Along the path
\(B+tG\), \(0\leq t\leq1\), accretivity excludes all zeros, and
\(\gamma_5(B+tG)\gamma_5=(B+tG)^\dagger\) makes its determinant
real and positive. The normalized Pfaffian square is that determinant;
its sign is fixed by continuation from `t=0`, where its value is
\(\sqrt{\det B}>0\), with the determinant taken on the complete
spin/site/color space. Thus the physical bare fluctuation Pfaffian ratio has
the same positive orientation throughout this window. The physical
unblocked Dirac operator may still have zero modes; none were removed
to obtain (11).

Explicitly, with `C_f` on the complete fine space, the oriented ratio is
\[
\frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}
=\det(A)^{1/4}\det(I-X^2)^{1/8}>0.
\tag{14a}
\]
The raw sign \(\operatorname{Pf}(C_f)=(-1)^V\) is not silently set
to one. The physical block's scalar \(3^{-6V_c}\) remains outside
(14a), exactly as in the original Gaussian identity.

## 5. One and two arbitrary real marks

Let \(\partial_u\), \(\partial_v\) be derivatives along any twice
differentiable real compact-link/mass family inside the window.
They may act on the same link, different links, or the gauge-dependent
average. Write subscripts for these derivatives in this section only.
All matrix products below retain their order:

For ordered link Lie derivatives, interpret each mixed subscript as
the same specified ordered derivative; do not interchange two link
derivatives. The derivation uses the product rule and cyclic matrix
trace, not commutation of the differential operators.

\[
\begin{aligned}
B_u&=m_u+W_u+Q_u^\dagger Q+Q^\dagger Q_u,\\
B_{uv}&=m_{uv}+W_{uv}+Q_{uv}^\dagger Q+Q_u^\dagger Q_v
                     +Q_v^\dagger Q_u+Q^\dagger Q_{uv},\\
G_u&=\sum_\mu\gamma_\mu(\nabla_\mu^c)_u,\qquad
G_{uv}=\sum_\mu\gamma_\mu(\nabla_\mu^c)_{uv},\\
A_u&=\{B,B_u\}-\{G,G_u\},\\
A_{uv}&=\{B,B_{uv}\}+\{B_u,B_v\}
                  -\{G,G_{uv}\}-\{G_u,G_v\},\\
E_u&=[B_u,G]+[B,G_u],\\
E_{uv}&=[B_{uv},G]+[B_u,G_v]+[B_v,G_u]+[B,G_{uv}].
\end{aligned}
\tag{15}
\]

For normalized derivative matrices at the point of evaluation, set
\(\alpha_u=A^{-1/2}A_uA^{-1/2}\),
\(\beta_u=A^{-1/2}E_uA^{-1/2}\), and the corresponding expressions
for `v` and `uv`. These are definitions at that point; differentiating
an operator square root is unnecessary. The `alpha` matrices are even
under \(\gamma_5\), and the `beta` matrices are odd. Let
\(Y=(I+X)^{-1}\), \(Z=(I-X^2)^{-1}\), and \(z=(1-q^2)^{-1}\).
In the following formulas \(\Phi\) denotes precisely the complete
relative action on the left of (11).

Direct differentiation of the two determinants gives

\[
\Phi_u=\frac14\operatorname{Tr}
  Z\bigl(X\beta_u-X^2\alpha_u\bigr).
\tag{16}
\]

For example, before using parity this is
\(\tfrac14\operatorname{Tr}[(I-Y)\alpha_u-Y\beta_u]\).
The linear terms \(\operatorname{Tr}X\alpha_u\) and
\(\operatorname{Tr}\beta_u\) vanish. The remaining products are even,
so the odd part of \(Y=(I-X)Z\) has zero trace.

The complete two-mark formula is

\[
\begin{aligned}
\Phi_{uv}=\frac14\operatorname{Tr}\bigl[
&Z(X\beta_{uv}-X^2\alpha_{uv})\\
&+Y(\alpha_v+\beta_v)Y(\alpha_u+\beta_u)
 -\alpha_v\alpha_u\bigr].
\end{aligned}
\tag{17}
\]

The last subtraction is essential: it differentiates the comparator
normalization, including its response to both marks. Equations
(15)–(17) include coincident-link and coincident-path terms.

For a matrix `H`, \(\|H\|_1\) denotes the sum of its singular values,
and \(\|H\|_2=(\operatorname{Tr}H^\dagger H)^{1/2}\).
The exact bounds are

\[
|\Phi_u|\leq\frac z4
 \bigl(q\|\beta_u\|_1+q^2\|\alpha_u\|_1\bigr),
\tag{18}
\]

\[
\begin{aligned}
|\Phi_{uv}|\leq\frac14\bigl[&
zq\|\beta_{uv}\|_1+zq^2\|\alpha_{uv}\|_1\\
&+z^2q^2(3-q^2)\|\alpha_u\|_2\|\alpha_v\|_2\\
&+2z^2q\bigl(\|\alpha_u\|_2\|\beta_v\|_2
             +\|\beta_u\|_2\|\alpha_v\|_2\bigr)\\
&+z^2(1+q^2)\|\beta_u\|_2\|\beta_v\|_2\bigr].
\end{aligned}
\tag{19}
\]

To prove (19), insert \(Y=Z-XZ\) into (17). Parity leaves the
`alpha-alpha` terms
\(Z\alpha_vZ\alpha_u-\alpha_v\alpha_u
+XZ\alpha_vXZ\alpha_u\), the `beta-beta` terms
\(Z\beta_vZ\beta_u+XZ\beta_vXZ\beta_u\), and four mixed
terms, each containing one `XZ` and one `Z`. Use
\(\|Z-I\|\leq q^2z\), \(\|Z\|\leq z\),
\(\|XZ\|\leq qz\), and
\(|\operatorname{Tr}HK|\leq\|H\|_2\|K\|_2\).
For the first group the resulting factor is
\(q^2z^2+q^2z+q^2z^2=q^2z^2(3-q^2)\).
The other displayed coefficients follow by counting the two
`beta-beta` and four mixed terms. This proves (19) without
commuting any derivative matrices.

These bounds do not carry an automatic volume factor. For genuinely
local marks the unnormalized derivatives in (15) have bounded support
and rank; \(\|A^{-1/2}\|\leq b^{-1}\) then bounds their normalized
trace and Hilbert–Schmidt norms by the corresponding original norms
times \(b^{-2}\). Their precise path footprint must still be charged
when building an October activity. No exponential separation estimate
is asserted by (18)–(19), and positive full traces must not be re-used
as positive pointwise local densities.

## 6. The block term is already present at a flat field

On an adjoint-flat field, all shortest paths agree inside each cell.
The internal-edge Neumann Wilson form on a cell of side three has
eigenvalues formed by sums from \(\{0,1/2,3/2\}\). The raw `Q` is
the normalized complete-cell average. Its quadratic form equals one
on cell-constant vectors and vanishes on their orthogonal complement.
Thus the full operator has

\[
m+\frac12\leq B\leq m+9,
\qquad \|X\|\leq\frac{17}{19+4m}.
\tag{20}
\]

The proof uses the internal edges only; external edges are nonnegative.
It remains valid with arbitrary flat holonomies and the original
thermal seam, after a gauge choice within each separate cell.
At `m=0`, the exact usable constants are

\[
q\leq\frac{17}{19},\qquad
z\leq\frac{361}{72},\qquad
\frac z8\leq\frac{361}{576}.
\tag{21}
\]

Equation (20) does not set `E` to zero. For example, already on a
periodic six-site axis with blocks `{0,1,2}` and `{3,4,5}`, the scalar
central derivative does not commute with the block-average quadratic
form. The exact verifier records this nonzero commutator. Tensoring
that operator identity with the other three site axes and full
spin/color spaces witnesses the same effect on the full four-dimensional
lattice. There is no restricted-sector determinant in (11).

## 7. Full inverse and original sources

The same relative operator gives the exact entire inverse

\[
L_{\rm op}^{-1}
=A^{-1/2}(I-X)(I-X^2)^{-1}A^{-1/2}(B-G).
\tag{22}
\]

This follows from \(L_{\rm op}^{-1}=(L_{\rm op}^\dagger
L_{\rm op})^{-1}L_{\rm op}^\dagger\). Every original source row in
the canonical exact Gaussian identity may be substituted in (22);
the linear source transport and quadratic contact remain distinct.

For clarity, let `F` contain all chosen original fine source rows and
let the odd source coordinates `eta` be placed on the left. With the
same physical retained spinor `chi`, define its complete odd row
\(J^T=\sqrt3\chi^TC_cQ+\eta^TF\). The inherited exact identity is
\[
\begin{aligned}
&\int d_C\lambda\;3^{-6V_c}
\exp\!\left[-\frac32
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)^TC_c
 \left(\chi-\frac{Q\lambda}{\sqrt3}\right)
 -\frac12\lambda^TC_fD_W\lambda+\eta^TF\lambda\right]\\
&\quad=3^{-6V_c}\frac{\operatorname{Pf}(C_fL_{\rm op})}
 {\operatorname{Pf}(C_f)}
 \exp\!\left[-\frac32\chi^TC_c\chi
              -\frac12J^T(C_fL_{\rm op})^{-1}J\right]\\
&\quad=3^{-6V_c}\det(A)^{1/4}\det(I-X^2)^{1/8}
 \exp\!\left[-\frac12\chi^TC_c
          (3-3QL_{\rm op}^{-1}Q^\dagger)\chi\right.\\
&\hspace{45mm}\left.
   +\sqrt3\eta^TF L_{\rm op}^{-1}Q^\dagger\chi
   -\frac12\eta^TF L_{\rm op}^{-1}C_f^{-1}F^T\eta\right].
\end{aligned}
\tag{23}
\]
The subscripts `f,c` only state the fine/coarse sizes of the unchanged
charge matrix. Both negative source-pairing signs in (23) follow from
the original left-source convention. Every term in each terminating
Grassmann exponential is retained. Equation (23) is the canonical
exact Gaussian identity with (14a) substituted; it is not claimed as a
new blocking formula.

The remainder of the geometric series for \((I-X^2)^{-1}\), after
power \(X^{2n}\), has operator norm at most
\(q^{2n+2}/(1-q^2)\). Independently,
\(\|L_{\rm op}^{-1}\|\leq b^{-1}\) follows from (3).
These facts do not replace the complete source-polynomial estimate
under the conditional interacting gauge law.

## 8. What remains for joint closure

This theorem makes one cancellation usable on the actual bare block:
odd powers of its full chiral-odd commutator never contribute to the
closed Majorana determinant, and all marks can be differentiated
before taking absolute values. The surviving terms begin quadratically
in that commutator. The commutator includes the physical averaging
term, so it is not itself a small measure of supersymmetry breaking.

The complete vector/ghost Hessian, the even spin-curvature content of
`A`, gauge integration, induced interactions, physical-source norms,
scale-history admission, and the critical mass trajectory remain.
In particular, the generic effective quadratic output need not retain
the simple Hermitian interval (3). The next step is to pair the
remaining `A` determinant with the actual gauge–ghost determinant
inside the same marked local norm and show that this admission is
preserved by the interacting step. No score change is requested.

## 9. Exact replay

Run `python3 -I -B verify_blocked_determinant.py` in this directory.
The script requires SymPy and writes `blocked_determinant_certificate.json`.
It checks the exact rational constants and the 24-dimensional sharpness
example, then independently checks the complete one- and two-mark
identities on a noncommuting rational adjoint-shift fixture with all
twelve spin/color positions. Negative controls detect omitted
normalizer derivatives, illegally reordered inverses, and omitted
mixed derivatives of `Q`.

The six-site flat block has
\(\|[Q^\dagger Q,\nabla^c]\|_2^2=4/3\), with diagonal entry
\(-1/3\) at site zero. This is a witness that the block term cannot
be omitted even at flat links. The proof, not that finite witness,
establishes (20) for the full flat family. None of the controls infers
the joint interacting closure theorem from a finite-dimensional replay.

## Sources

- [N15, Q1–Q5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md).
- [Uniform bare block, equations (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e390def809a24cfd56b12b5516429b48633099e/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md).
- [Canonical physical Gaussian normalization, equations (3)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md).

