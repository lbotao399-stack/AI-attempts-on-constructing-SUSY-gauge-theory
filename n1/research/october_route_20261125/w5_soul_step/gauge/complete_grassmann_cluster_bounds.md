# Complete even Grassmann logarithms in the October support norms

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, sources agent.
Task: W5, [Issue 119][issue]. Canonical input:
82be13a88f2fc0b8f30fa39f2201da0fc538b63f.

**Result.** The October signed connected-graph cancellation,
repeated-address logarithm and complete forced-copy estimates extend
to the full even Grassmann algebra with their original scalar
constants. This note proves the extension, a factorially weighted
ordered-derivative bound, and an explicit origin-to-hit norm
conversion. Every retained Majorana degree and every supplied
physical source coefficient is included. A local bound is independent
of the lattice period when its stated input budgets are.

The additional physical input is identified in Section 10. It
concerns the actual conditional measure of W1. Neither that supplier
nor a complete W5, C15 or C17 closure is claimed here. This is an
analytic proof, not a new Lean verification.

## 1. The original conditional integral

Claude Code (Anthropic)'s [PR124 route][route] and [PR129 W1][w1]
write the exact gauge step as
\[
\begin{aligned}
\nu_V(dU)
&=\frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}
        {\rho_{k-1}(V)}\,dU,\\
E_{k-1}(V,\chi)&=\int\nu_V(dU)\,R_k(U,\chi),\\
\Phi_{k-1}(V,\chi)&=-\log E_{k-1}(V,\chi).
\end{aligned}
\tag{1}
\]
Here \(f_k\) is W1's complete Pfaffian ratio multiplied by its
interacting Grassmann expectation. The original \(R_k\) has body
one: its value when all retained generators are zero is one.
W1's reality, gap and nonvanishing hypotheses give the positive body
used to normalize (1). The density, source transport, normalization
and all original contacts remain in (1).

The theorem below concerns complete activity prices. Representing
(1) by activities satisfying those prices is an additional assertion
about the physical integral. Positivity of \(\nu_V\) does not supply
its connected correlation decay.

The immutable October source is yang-mills-group/YM at
b379615f559643d30b49fb2e05e1efb83d755fc8, prefix
submissions/openai-20261028/submission; its archive is
yang-mills-group/OpenAI-YM-20261028 at
3456e5e75cf8d4cd558955a5c7638fba2d68f464.
The scalar reconstruction is [PR114][reproduction] at
42404cfdde804e3fbac854066dbb43e9c1c7cae3.
Exact source files, hashes, declarations and use limits are in
[source_registry.json](source_registry.json).

## 2. Complete coefficients and ordered derivatives

Keep all twelve retained Majorana generators per site, every original
odd source tag and every commuting source tag. The ordered exterior
monomials are \(\chi_I,\eta_A\); \(J^\alpha\) is an ordinary source
monomial with nonnegative integer powers. The prescribed weights
\(h>0\) and source radii \(\rho>0\) retain the original physical
couplings in their coefficients. Use the complete norm
\[
F=\sum_{I,A,\alpha}F_{I,A,\alpha}\chi_I\eta_AJ^\alpha,\qquad
|F|_{h,\rho}
=\sum_{I,A,\alpha}h^{|I|}\rho^{A+\alpha}|F_{I,A,\alpha}|.
\tag{2}
\]
The radius product uses the actual tag radii. The sum includes
the body, saturation and all coincident coefficients. For a
commuting or countable source family, finiteness of the complete
weighted sum is a hypothesis. This is a coefficient norm on the
full spinor algebra, not a selected spinor component.

Exterior multiplication with its original signs and ordinary
convolution give
\[
|FG|_{h,\rho}\le |F|_{h,\rho}|G|_{h,\rho}.
\tag{3}
\]
Every activity below is even in the joint algebra. An odd physical
insertion paired with its odd tag is allowed. The even algebra is
commutative. No source factor is removed in its norm. A repeated
generator vanishes by the exterior identity; distinct time-labelled
source tags remain distinct generators.

Use the original October BudgetPoint fields power, order, threshold,
supportExponent and \(B\). For an unmasked regular coefficient
supported on \(X\) and anchored at \(o\in X\), use
\[
\begin{aligned}
|F|_{o,X;h,\rho}
={}&\sum_{I,A,\alpha}h^{|I|}\rho^{A+\alpha}
 \sum_{j=0}^{\mathrm{order}}\frac1{j!}\\
&\quad\cdot
\sup_{\substack{U\in\mathrm{Healthy}(X)\\
                 \ell=(A_1,\ldots,A_j)\\
                 \mathrm{dirBound}(o,A_i)}}
|\mathrm{leftDerivs}(F_{I,A,\alpha},\ell,U)|.
\end{aligned}
\tag{4}
\]
The coefficient sum is outside the supremum. Arbitrary joint gauge
dependence is therefore paid coefficient by coefficient. The
original direction bound is
\[
\|A_e\|\le\mathrm{threshold}\,
 (1+\mathrm{sep}(e.1,o))^{\mathrm{power}}.
\tag{5}
\]
These are ordered real left-increment derivatives, not commuting
partial derivatives. Coefficient tensors can transform covariantly;
the full polynomial retains its original gauge covariance. A
scalar theorem only for gauge-invariant tests does not automatically
apply to these tensors.

For one coefficient, the scalar supBounds norm divided by
\(\mathrm{order}!\) is at most (4); (4) is at most the scalar norm
times \(\sum_{j=0}^{\mathrm{order}}1/j!\). The same comparison holds
after the coefficient sum. Thus this is an explicit norm comparison.

Every left derivative is a derivation, so
\[
\mathrm{leftDerivs}(FG,\ell)
=\sum_{A\subseteq\{1,\ldots,j\}}
 \mathrm{leftDerivs}(F,\ell|_A)\,
 \mathrm{leftDerivs}(G,\ell|_{A^c}).
\tag{6}
\]
Both sublists preserve order. No derivatives are commuted. There
are \(\binom jr\) subsets of size \(r\), and the factor \(1/j!\)
cancels this number against \(1/(r!(j-r)!)\). On a common anchor
and common domain,
\[
|FG|_{o,X;h,\rho}
\le |F|_{o,X;h,\rho}|G|_{o,X;h,\rho}.
\tag{7}
\]

This estimates genuine derivatives of finite products. The theorem
below proves absolute convergence of the corresponding jet series.
Identification with derivatives of an infinite sum requires normal
\(C^{\mathrm{order}}\) convergence on a common neighbourhood.
At the closed Healthy boundary the original Regular/common-germ
condition must still be supplied; bounded jets on that closed set
alone do not prove it. Hard flags, eligibility indicators and masked
activities are not differentiated here.

## 3. Exact payments for anchors and the two rooted norms

The literal October ball and cover estimates are
\[
|\mathrm{halo}_B D|\le(2B+1)^4|D|,\qquad
|X|\le(2B+1)^4\mathrm{coverNumber}(B,X).
\tag{8}
\]
A minimizing connected cover has a simple path in the original
October adjacency \(\mathrm{sep}\le1\), which permits diagonal
steps in its maximum-coordinate distance. Its length is at most
the cover's cardinality minus one, and the metric triangle
inequality bounds the separation by that length. Thus, for
\(o,x\in X\ne\varnothing\), including wrapping supports,
\[
1+\mathrm{sep}(o,x)
\le(2B+1)^4\mathrm{coverNumber}(B,X).
\tag{9}
\]
The metric triangle inequality also gives
\[
1+\mathrm{sep}(e.1,x)
\le(1+\mathrm{sep}(e.1,o))(1+\mathrm{sep}(o,x)).
\tag{10}
\]

Consider a product with supports \(X_i\), anchors \(o_i\), and full
support \(Y=\bigcup_iX_i\), whose overlap graph is connected.
The unshuffle formula distributes a *total* of at most order
derivatives. Equations (9)–(10) give, for every \(x\in Y\),
\[
\left|\prod_iF_i\right|_{x,Y;h,\rho}
\le
\bigl[(2B+1)^4\mathrm{coverNumber}(B,Y)\bigr]^{
      \mathrm{power}\,\mathrm{order}}
\prod_i|F_i|_{o_i,X_i;h,\rho}.
\tag{11}
\]
There is no multiplication of the derivative count by the number
of factors. For an additional support reserve \(\epsilon>0\),
the corresponding exponential-series term gives
\[
\begin{aligned}
&\bigl[(2B+1)^4\mathrm{coverNumber}(B,Y)\bigr]^{
       \mathrm{power}\,\mathrm{order}}\\
&\quad\le
(2B+1)^{4\,\mathrm{power}\,\mathrm{order}}
\frac{(\mathrm{power}\,\mathrm{order})!}
     {\epsilon^{\mathrm{power}\,\mathrm{order}}}
e^{\epsilon\mathrm{coverNumber}(B,Y)}.
\end{aligned}
\tag{12}
\]
This reserve must come from available calendar slack. It is separate
from reserves already spent on branching or forced restoration.

EBound sums at the declared *origin*, while Hit and KBound sum
over supports *hitting* a site. Suppose \(b_i\ge0\), \(o_i\in X_i\)
and
\[
\sup_o\sum_{i:o_i=o}
 b_i e^{(a+\epsilon)\mathrm{coverNumber}(B,X_i)}\le\gamma.
\tag{13}
\]
If \(x\in X_i\) and \(\mathrm{sep}(x,o_i)=d\), (9) implies
\(\mathrm{coverNumber}(B,X_i)\ge(d+1)/(2B+1)^4\).
There are at most \((2d+1)^4\) origins at separation \(d\).
Therefore
\[
\sup_x\sum_{i:x\in X_i}b_i e^{a\mathrm{coverNumber}(B,X_i)}
\le\gamma\sum_{d=0}^{\infty}(2d+1)^4
 e^{-\epsilon(d+1)/(2B+1)^4}.
\tag{14}
\]
For \(s=\epsilon/(2B+1)^4>0\), the exact convergent sum is
\[
\sum_{d=0}^{\infty}(2d+1)^4e^{-s(d+1)}
=
\frac{e^{-s}(1+76e^{-s}+230e^{-2s}+76e^{-3s}+e^{-4s})}
     {(1-e^{-s})^5}.
\tag{15}
\]
Expand \((2d+1)^4\), apply \((z\,d/dz)^j\) for \(0\le j\le4\)
to \((1-z)^{-1}\), and set \(z=e^{-s}\). The finite torus has
no more origins than this infinite-lattice majorant. This is a
sufficient conversion, not an equality of the two norms. If both
(12) and (14) are used, each needs its own support reserve.

## 4. The full signed connected logarithm

Keep the original labels, their nonempty supports \(X_i\), and
their actual symmetric reflexive conflict relation \(R\), satisfying
\[
R(i,j)\ \Longrightarrow\ X_i\cap X_j\ne\varnothing.
\tag{16}
\]
No conflict is added to manufacture a factorization. Let \(w_i\)
be even activities and \(b_i\) their nonnegative complete norm
majorants, uniformly on the stated gauge domain. Suppose
\[
\begin{gathered}
a\ge0,\quad\gamma>0,\quad\delta>0,\qquad
\frac{4(2B+1)^4\gamma}{\delta}\le q<1,\\
\sup_x\sum_{i:x\in X_i}
 b_i e^{(a+\delta)\mathrm{coverNumber}(B,X_i)}\le\gamma.
\end{gathered}
\tag{17}
\]
A tuple \(z:\operatorname{Option}(\operatorname{Fin}j)\to\iota\)
has \(j+1\) occurrences. Equal physical labels at different
occurrences are retained. The original signed coefficient is
\[
\operatorname{coefficient}(R,z)
=\sum_{\substack{G\ \mathrm{connected}\\
                 G\subseteq\operatorname{pot}(R,z)}}(-1)^{|G|},
\tag{18}
\]
where the potential graph joins distinct occurrences with conflicting
labels. Define the complete hard-core gas and connected series by
\[
\begin{aligned}
\operatorname{Gas}(R,w)
&=\sum_{D\ \mathrm{finite,\ compatible}}\prod_{i\in D}w_i,\\
\operatorname{Log}(R,w)
&=\sum_{j=0}^{\infty}\frac1{(j+1)!}
 \sum_z\operatorname{coefficient}(R,z)\prod_vw_{z(v)}.
\end{aligned}
\tag{19}
\]
Compatibility means distinct labels do not conflict; the empty gas
term is one. Then
\[
\boxed{\displaystyle
\sum_{j=m}^{\infty}\frac1{(j+1)!}
\sum_{\substack{z\\x\in Y=\bigcup_vX_{z(v)}}}
e^{a\mathrm{coverNumber}(B,Y)}
\left|\operatorname{coefficient}(R,z)\prod_vw_{z(v)}\right|_{h,\rho}
\le\frac{\gamma q^m}{1-q}.}
\tag{20}
\]
If \(b_i\) instead majorizes the anchored jet norm (4), and its
input exponent is \(a+\epsilon+\delta\), the full anchored
ordered-jet sum is at most
\[
\boxed{\displaystyle
(2B+1)^{4\,\mathrm{power}\,\mathrm{order}}
\frac{(\mathrm{power}\,\mathrm{order})!}
     {\epsilon^{\mathrm{power}\,\mathrm{order}}}
\frac{\gamma q^m}{1-q}.}
\tag{21}
\]
The gauge domain for each term is Healthy \(Y\), with the regularity
qualification after (7).

### Proof with the original factorials

Summing the Hit estimate over a support gives
\[
\begin{aligned}
\sum_{i:X_i\cap Y\ne\varnothing}
 b_i e^{(a+\delta)\mathrm{coverNumber}(B,X_i)}
&\le |Y|\gamma\\
&\le(2B+1)^4\gamma\mathrm{coverNumber}(B,Y).
\end{aligned}
\tag{22}
\]
Divide its summand by
\((2B+1)^4\gamma\max\{\delta\mathrm{coverNumber}(B,Y),1\}/\delta\).
The resulting nonnegative child weights sum to at most one.
The exact payment for \(k\) children is
\[
\max\{\delta\mathrm{coverNumber}(B,Y),1\}^k
\le k!\,e^{\delta\mathrm{coverNumber}(B,Y)}.
\tag{23}
\]
It follows from one term of the exponential series when the
argument is at least one, and from \(k!\ge1\) otherwise.
Summing over all parent maps on \(j\) nonroot occurrences gives
\[
\sum_{\mathrm{parent\ maps}}\prod_v(\#\mathrm{children}(v))!
=j!\binom{2j}{j}\le j!4^j.
\tag{24}
\]
For fixed child counts the number of maps is \(j!\) divided by
their factorial product. The number of weak compositions of \(j\)
into \(j+1\) parts is \(\binom{2j}{j}\). Maps with cycles only
enlarge this nonnegative tree estimate.

Take the absolute value *after* the connected graph signs have
been summed. The October breadth-first parent rule partitions
connected graphs into intervals from a fixed stem to its permitted
edge set. Toggling any optional edge pairs opposite signs; an
interval without an optional edge has absolute sum one. Thus
\[
|\operatorname{coefficient}(R,z)|
\le\#\{\text{admissible rooted trees on the occurrences}\}.
\tag{25}
\]
For a fixed tuple, every graph multiplies the same even algebra
product. It factors out of the signed graph sum, so its exterior
signs do not alter this cancellation.

Connected overlap allows minimizing covers to be united through
their common sites:
\[
\mathrm{coverNumber}(B,\textstyle\bigcup_vX_{z(v)})
\le\sum_v\mathrm{coverNumber}(B,X_{z(v)}).
\tag{26}
\]
Equations (22)–(26) and submultiplicativity give the fixed-\(j\)
bound \(\gamma q^j\). There are \(j+1\) possible root occurrences,
cancelling the factor \(j+1\) between \((j+1)!\) in (19) and
\(j!\) in (24). The tree factor left over is
\([4(2B+1)^4\gamma/\delta]^j\).
Its geometric tail proves (20). Apply (11)–(12) before summing
to obtain (21).

Every estimate holds on every finite subalphabet. Bounds on all
finite subsets prove the claimed absolute summability for a
countable alphabet. These are the original Trees, Ursell and
Clusters arguments, with (3) as the algebra replacement.

## 5. The exact gas identity and the complete body normalization

For a finite label set, the component containing the first occurrence
gives the coefficient recurrence
\[
(m+1)\operatorname{gasRow}(m+1)
=\sum_{j=0}^{m}(j+1)\operatorname{logRow}(j)
                         \operatorname{gasRow}(m-j).
\tag{27}
\]
This is a polynomial identity over every commutative algebra.
It includes repeated labels in logRow. Introduce a scalar parameter
multiplying every activity. The logarithm series and its derivative
converge for its absolute value less than \(q^{-1}>1\), by (20).
Equation (27) shows that the derivative of
\(\operatorname{Gas}(tw)\exp[-\operatorname{Log}(tw)]\) is zero.
Its value at zero is one. At \(t=1\),
\[
\operatorname{Gas}(R,w)=\exp\operatorname{Log}(R,w),\qquad
\operatorname{Gas}(R,w)^{-1}=\exp[-\operatorname{Log}(R,w)].
\tag{28}
\]
The same conclusion holds for countably many labels by finite
exhaustion and absolute convergence. Indeed,
\(\sum_i b_i\le|\Lambda|\gamma\), so the full gas norm is at most
\(\exp(|\Lambda|\gamma)\); (20) bounds the global logarithm norm
by \(|\Lambda|\gamma/(1-q)\).

Evaluation at all fields and sources equal to zero is the body map.
It is an algebra homomorphism. If the body coefficients are real,
(28) makes the body of the gas strictly positive. The logarithm of
the body-normalized gas is exactly
\[
\log\frac{\operatorname{Gas}(R,w)}
              {\operatorname{Gas}(R,w)|_{\chi=\eta=J=0}}
=
\operatorname{Log}(R,w)
-\operatorname{Log}(R,w)|_{\chi=\eta=J=0}.
\tag{29}
\]
This retains the complete nonconstant coefficient family. Removing
the single body coefficient is contractive in (2), so it introduces
no additional constant. For a purely exterior algebra the normalized
logarithm is also the exact finite nilpotent logarithm. For commuting
sources (28) specifies the analytic branch in the complete weighted
algebra.

The global scalar logarithm remains extensive. Rooted smallness
does not imply a global inequality such as
\(|\langle e^{-W}\rangle-1|<1\). W1 S.6–S.7 distinguishes those
claims. The proof here obtains nonvanishing from the complete
connected series, without assuming closeness of a volume-extensive
scalar factor to one.

For one repeated label the gas is \(1+w\); the coefficient on
\(j+1\) occurrences is \((-1)^j j!\). Thus its logarithm term is
\((-1)^j w^{j+1}/(j+1)\). Keeping only distinct labels in (19)
would already fail this identity. A finite number of Grassmann
generators does not truncate the occurrence series when activities
have scalar bodies.

## 6. All source coefficients and their connected correlations

Every coefficient is bounded by (20) divided by its actual positive
weight \(h^{|I|}\rho^{A+\alpha}\). For an ordinary source derivative
at zero the coefficient is multiplied by \(\prod_s\alpha_s!\).
An ordered exterior source derivative has its original exterior
sign and no such factorial. All original contacts stay in these
coefficients; coincident supports are not excluded.

Suppose every activity support contains the supports of its actual
source tags. For a coefficient whose prescribed source support
is \(Y\ne\varnothing\), every contributing cluster contains \(Y\).
If an additional exponent \(\epsilon'>0\) has been paid in (17),
the corresponding coefficient sum with outgoing exponent \(a\)
has the additional factor
\[
e^{-\epsilon'\mathrm{coverNumber}(B,Y)}.
\tag{30}
\]
Indeed, the stronger cluster weight contains
\(e^{\epsilon'\mathrm{coverNumber}(B,\mathrm{unionOf})}\), which
is at least \(e^{\epsilon'\mathrm{coverNumber}(B,Y)}\).
Choose any \(x\in Y\) and apply (20). This is a connected source
decay estimate under a complete support supplier. It does not assert
that a nonlocal smearing has a small support or a small primal norm.

If all source-dependent activities meet a finite set \(Y\), source
subtraction removes every cluster avoiding \(Y\). Equations
(20), (28) and (3) give the complete normalized generating bounds
\[
\begin{aligned}
\left|\log
 \frac{\operatorname{Gas}(R,w(\chi,\eta,J))}
      {\operatorname{Gas}(R,w(\chi,0,0))}\right|_{h,\rho}
&\le |Y|\frac{\gamma}{1-q},\\
\left|
 \frac{\operatorname{Gas}(R,w(\chi,\eta,J))}
      {\operatorname{Gas}(R,w(\chi,0,0))}\right|_{h,\rho}
&\le \exp\!\left[|Y|\frac{\gamma}{1-q}\right].
\end{aligned}
\tag{31}
\]
The sources and their normalization are inside the complete input
budget. A source already extracted into a separate reference factor
must be paid with that factor's complete norm.

For clarity, the exact relation to the cumulants of (1) is purely
algebraic. Write \(R_k=e^{-\Phi'_k}\). With no external sources,
it is \(\Phi'_k\) that has zero Grassmann body, while \(R_k\)
has body one. With the full source family present, normalization
evaluates all retained generators and all source tags at zero.
For each coefficient of the full formal source family, the
moment–cumulant formula is
\[
\begin{aligned}
-\log\int\nu_V\,e^{-\Phi'_k}
={}&\sum_{n\ge1}\frac{(-1)^{n+1}}{n!}
 \sum_{\pi\ \mathrm{partition\ of}\ \{1,\ldots,n\}}
 (-1)^{|\pi|-1}(|\pi|-1)!\\
&\hspace{8mm}\cdot
 \prod_{A\in\pi}\int\nu_V\,
                 \prod_{i\in A}\Phi'_k .
\end{aligned}
\tag{32}
\]
Every copy in a partition block is integrated against the same
conditional law. No factorization of that law is assumed.
For finitely many exterior generators the zero-body series is
nilpotent and the displayed identity is finite. With commuting
sources it is a coefficient identity at their origin; evaluating
an infinite sum requires the asserted complete analytic convergence.
Equation (32) alone is not a spatial estimate. The local convergence
and correlation conclusions require the actual connected activity
supplier of Section 10.

## 7. Every forced label and every positive multiplicity

For a forced support \(Y\), the October cut sets an unforced
activity to zero when its support meets \(Y\). The signed
logarithm loses exactly its terms whose full support meets \(Y\).
Thus, in the complete even algebra,
\[
\begin{aligned}
\operatorname{Gas}(R,\operatorname{cut}(X,Y,w))
={}&\operatorname{Gas}(R,w)\\
&\cdot\exp\!\left[-\sum_{\text{clusters hitting }Y}
              \operatorname{term}(R,w)\right].
\end{aligned}
\tag{33}
\]
The norm of the missing-log tail from \(j=m\) is at most
\(|Y|\gamma q^m/(1-q)\). Its signs remain in (33). There is no
order inequality between Grassmann-valued quantities.

The restored alphabet consists of original forced labels and
missing-log cluster labels. For a finite set of distinct atom
labels with positive multiplicities \(n_i\), keep the full
copy weight
\[
\operatorname{manyW}(w,(n_i))
=\prod_i\frac{w_i^{\,n_i}}{n_i!},\qquad
n_i\ge1,\qquad
\operatorname{card}=\sum_i n_i.
\tag{34}
\]
Identical labels in different copies are not removed. The original
forced eligibility tests remain in the actual amplitudes.

Here are the exact scalar majorant hypotheses of
Omissions.restore. Use \(b_i\) for unforced complete norms and
\(d_i\) for forced complete norms; \(A\ge0\) is the outgoing
support exponent. Both families have nonempty complete supports.
Assume
\[
\begin{gathered}
\mathrm{Ready}(X,B,b,A+\delta',\gamma,\delta,q),\\
\mathrm{Hit}(Y,B,d,A+\delta',c),\qquad \delta'>0,\\
t\ge1,\quad0\le\sigma<1,\quad\mu\ge0,\\
\frac{t e^\mu c}{1-\sigma}
+\frac{t\gamma}{(1-\sigma)(1-q)}
\le\eta,\qquad
0<\eta\le\sigma,\qquad
\frac{4(2B+1)^4\eta}{\delta'}\le q'<1 .
\end{gathered}
\tag{35}
\]
Ready means precisely (17), with its listed outgoing exponent.
Then the complete connected forced-copy family satisfies
\[
\boxed{\displaystyle
\sum_{\substack{\text{connected copies hitting }x\\
                 \text{at least one forced atom}\\
                 \operatorname{card}\ge m}}
e^{A\mathrm{coverNumber}(B,\mathrm{full\ support})}
|\operatorname{manyW}|
\le t^{-m}e^{-\mu}\frac{\eta}{1-q'}.}
\tag{36}
\]

To prove this, inflate each atom norm by
\(t e^{\mathrm{mark}}/(1-\sigma)\), where its mark is \(\mu\)
for a forced atom and zero otherwise. The two Hit contributions
are exactly the two terms on the left of (35). A single-label
Hit bound, using a site in its nonempty support, gives
\(t e^{\mathrm{mark}}|w_i|/(1-\sigma)\le\eta\le\sigma\).
In particular \(t e^{\mathrm{mark}}|w_i|\le\sigma\).
Apply the multiplicity series to this tilted norm:
\[
\sum_{n=1}^{\infty}\frac{(t e^{\mathrm{mark}}|w_i|)^n}{n!}
\le\sum_{n=1}^{\infty}
 t e^{\mathrm{mark}}|w_i|\sigma^{n-1}
=\frac{t e^{\mathrm{mark}}|w_i|}{1-\sigma}.
\tag{37}
\]
The original distinct-connected-set tree bound now applies to
the inflated weights. Its numberings cancel the distinct-set
factorials. The full copy weight gains
\(t^{\operatorname{card}}e^{\mu(\#\mathrm{forced\ copies})}
\ge t^m e^\mu\); remove it to obtain (36).
This proof uses (3) for every copy, so it controls the full
Grassmann and source polynomial.

A value bound for forced amplitudes does not create their gauge
derivatives. Smooth forced factors, if separately supplied, admit
the ordered-jet estimate with the additional anchor payment (12).
Hard flags and state-pool tests remain undifferentiated. A complete
physical restoration identity is a separate supplier; a positive
majorant is not that identity.

## 8. The literal October source-switch constants

The mixed-source implementation uses Garden.Plot, Bikes and Cash.
The original notation pledgeA, pledgeX, pledgeQ and sailUp satisfies
\[
\begin{gathered}
\mathrm{pledgeQ}=10(\mathrm{pledgeA}+\mathrm{pledgeX}),\\
\mathrm{forced\ budget}
=\mathrm{pledgeX}\,e^{-\mathrm{mark}},\qquad
0\le\mathrm{sailUp}\le\tfrac12 .
\end{gathered}
\tag{38}
\]
With \(t=2\), \(\sigma=\tfrac12\), the combined budget in (35) is
\[
4\mathrm{pledgeX}
+\frac{4\mathrm{pledgeA}}{1-\mathrm{sailUp}}
\le4\mathrm{pledgeX}+8\mathrm{pledgeA}
\le10(\mathrm{pledgeA}+\mathrm{pledgeX}).
\tag{39}
\]
Under the original second-tree conditions with \(q'\le\tfrac12\),
(36) becomes
\[
2^{1-m}e^{-\mathrm{mark}}\mathrm{pledgeQ}.
\tag{40}
\]
This is the full-tail extension of Dreams.bright, whose displayed
instance has \(m=0\). Dreams.fair and Dreams.fairs retain,
respectively, the signed coefficient divided by the occurrence
factorial and every positive copy factorial.

There is no factor counting Grassmann generators in (39)–(40).
The *input* prices must, however, be the complete coefficient
prices. The original Switch.Paid controls the scalar switched
sources defined there. Identifying its source family with the
Majorana family of (1) requires a supplier; the common word
"source" does not make them identical. Extra reserves for (12)
or (14) must also fit the existing calendar inequalities.

## 9. When a scalar multilinear estimate lifts with constant one

Suppose an actual scalar multilinear integration or cumulant kernel
has a norm estimate by the product of its scalar input prices.
Suppose its domain includes every coefficient tensor needed by
the full original polynomial, with its gauge transport and its
normalized conditional denominator. Expand only for the purpose
of evaluating the complete norm (2), retaining every exterior sign.
Multilinearity, the triangle inequality and the multiplicativity
of the radii then give the same estimate for the full algebra.
There is no factor equal to the number of coefficients.

For ordered gauge derivatives the same argument uses (6) and
the coefficient sum outside the supremum in (4). It requires
the scalar kernel's complete differentiated estimate, including
all derivatives of its measure and normalization. A bound for
undifferentiated integration does not provide that estimate.

This gives a precise extension principle, not a new physical
correlation theorem. In particular a scalar theorem only for
gauge-invariant test functions cannot be applied silently to
covariant coefficient tensors with open spinor or colour labels.
Either the kernel theorem must handle them jointly, or a fully
gauge-covariant complete-polynomial norm estimate must be proved.
No operator norm is substituted for (2).

## 10. The exact physical supplier still required for W5

The following is a sufficient physical supplier, stated as a
testable identity and quantitative obligations. After the original
reference quadratic form has been separated as in W4, prove
\[
\int\nu_V(dU)\,R_k(U,\chi,\eta,J)
=
e^{-\frac12\chi^T C D_{\mu,z}(V)\chi}
\frac{\operatorname{Gas}(R,w(V,\chi,\eta,J))}
     {\operatorname{Gas}(R,w(V,0,0,0))}.
\tag{41}
\]
Here \(D_{\mu,z}\) is the route's complete chosen reference operator.
If the reference has a physical source coupling, its complete
factor and contacts must appear on the right as well. All remaining
terms, including degrees zero and two generated by nonlinear
integration, stay in the gas; they are not discarded.

The supplier must establish each of the following for the actual
law (1).

1. **Exact representation.** Equation (41) holds coefficient by
   coefficient with the original kernel, Haar integration, tags,
   body factor \(f_k\), normalization, and complete forced-sector
   restoration. The original \(R_k\) is used, with its transported
   source dictionary and contacts.
2. **Locality and regularity.** Each complete support records the
   actual gauge dependence, every source support and every forced
   eligibility test. It has the original gauge covariance and real
   ordered derivatives. Derivatives of the normalized law include
   all its density and denominator responses. The common-germ
   requirement at Healthy boundaries remains part of Regular.
3. **Complete numerical prices.** The original positive scalar
   prices majorize the full coefficient norm (2), or the full
   ordered-jet norm (4) as appropriate. They satisfy (17), (35)
   and the budget conversions actually used. Constants may depend
   on the fixed level and prescribed parameters, but must have
   the period uniformity required by the calendar.
4. **Actual correlated events.** Forced and optional warning
   probabilities are estimated jointly in the same configuration.
   Products of marginal probabilities cannot replace their
   actual joint probability.
5. **Parameter order.** Widths, threshold, covariance and support
   reserves are chosen in the source's permitted order before
   the final large-scale threshold. New \(\epsilon\) payments in
   (12), (14) or (30) cannot reuse already spent slack.

Under these explicit hypotheses, (20)–(21), (29)–(31) and
(36) apply to the *actual* gauge step. Its complete logarithm is
\[
\Phi_{k-1}
=\tfrac12\chi^T C D_{\mu,z}(V)\chi
-\operatorname{Log}(R,w(V,\chi,\eta,J))
+\operatorname{Log}(R,w(V,0,0,0)),
\tag{42}
\]
with any original reference source factor retained. This is a
proved implication from a physical supplier, not proof that the
supplier holds along the interacting trajectory.

### Where the original October construction obtains its prices

The source chain is concrete. In
CONNECTED_ACTIVITY_JETS_E6/Issue.lean, Target.Invoices contains
intake, GrantBodies, acquired Buy bounds and vapors. The last
field includes *same-configuration* estimates of the form
\[
Y.\mathrm{dice.real}(Y.\mathrm{catastrophe}(v))
\le E^{|v|}
\tag{43}
\]
and the implication from all detectors being nonzero to membership
in that catastrophe. Equation (43) is not a consequence of
positivity. It is an input supplied by the actual physical analysis.

Batch.Cash.circulates packages these invoices. Mixed.mixed_hit
and Garden.accrued convert the supplied accounts into Hit prices.
Garden.field gives the literal two budgets and the numerical
payment (39). Dreams.fair/fairs carry the signed logarithm and
all copy factorials into Switch.Paid, and Dreams.bright applies
the complete forced restoration. The original chain also retains
the physical masks, state pools, locality and support conditions.

Replacing the pure-gauge body density by \(\rho_k f_k\) in (1)
requires proving the corresponding invoices for that modified
measure and the complete Majorana/source coefficient family.
The old pure-gauge theorem is not automatically such a proof.
The companion finite-volume October kernel positivity lemma can
supply positivity and integrability when its hypotheses hold;
it supplies no connected decay estimate by itself.

The prior [PR111 global-tag locality counterexample][globaltag]
already shows that a positive normalized measure can retain a
nondecaying covariance between distant supports. This note does
not duplicate that auxiliary example and does not use positivity
as a mixing hypothesis.

## 11. Conclusions that remain separate

The new results are the complete even-algebra extension,
ordered-derivative and anchor costs, full normalized source
bounds, explicit origin-to-hit conversion, and the retained
physical-supplier interface. They do not establish:

- the actual supplier (41) with its uniform complete prices;
- extraction of the next \(\mu,z\) and contraction of the remaining
  interaction, or the next spectral gap required by W1;
- global scalar closeness from a rooted norm;
- reality of a physical output without its original conjugation
  identity;
- W7's final Berezin partition nonvanishing merely from the body
  normalization in (1);
- a physical-resolution smearing estimate without paying its
  complete original primal source norm, or a critical soft-mass
  trajectory.

Thus no unchanged whole criterion, point or route status is
awarded by this note.

## 12. Independent finite checks and their precise role

The independently authored finite verifier is
[verify_grassmann_clusters.py](../verify_grassmann_clusters.py).
Its outputs are
[grassmann_cluster_certificate.json](../grassmann_cluster_certificate.json)
and the
[complete compressed coefficient tables](../grassmann_cluster_tables.json.gz).
Its exact finite scope and independent replay are recorded in
[independent_finite_review.md](independent_finite_review.md).

Those calculations test complete finite exterior products, repeated
label gas/log coefficients, body-normalized source coefficients,
ordered noncommuting derivative unshuffles and the polynomial
numerator in (15). Finite occurrence order and finite tag families
do not prove the all-order, countable-label or physical supplier
claims. The analytic argument above proves the all-order extension
under its explicit hypotheses.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[route]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/ROUTE.md
[w1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md
[reproduction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42404cfdde804e3fbac854066dbb43e9c1c7cae3/research/october_ym_reproduction_20261125/rg_closure/derivation/absolute_sums_rg_closure.md
[globaltag]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0d6283ea26755b4393ee75194c68b03fc33a6427/n1/research/october_rg_inheritance_audit_20261125/symmetry/symmetry_audit.md


