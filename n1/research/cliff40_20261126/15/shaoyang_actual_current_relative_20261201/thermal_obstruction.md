# Fixed-band obstruction to one-cut positive comparison

1 December 2026, Asia/Shanghai. Operator: Guo Shaoyang.
Author: ChatGPT, GPT-6 Astra Pro, /root.
Related #149, B08, Wilson–Majorana source interface.
This note proves an AUXILIARY thermal-transfer counterexample to a proposed
comparison inference. It does not construct a Wilson law or assign values to
the interacting Wilson transfer spectrum.

## 1. The comparison being tested

Use the complete paired forms H,Q of PR #242 at
fbf6871ce7471c00c9fff0694faa8bd5a1161cc2, and the actual finite commutator
formula (9) of PR #239 at 890995fbbfb84c8b839ad648dcfa45799e28498f.
For M_X=T J_X T and N=3t, the full two-arc form is

\[
 H_s(X,Y)=\frac{\operatorname{Re}\operatorname{Tr}
 (T^{s-2}M_X^\dagger T^{N-s-2}M_Y)}{N^3 Z},
 \qquad Z=\operatorname{Tr}T^N ,
 \quad Q=\frac{H_{t-1}-H_{t+1}}2.                         \tag{1}
\]

All sources used below are real symmetric; summing both ordered state pairs
in (1) gives exactly the paired form in #242. No individual ordered leg is
asserted to have this adjoint symmetry. The physical application must use
complete marks, including the electric density/source/cubic contacts.

A tempting step is to infer a small propagated magnetic form from
one-cut source-square domination in BOTH orders:

\[
 J_B^\dagger J_B\preceq J_\chi^\dagger J_\chi,\qquad
 J_BJ_B^\dagger\preceq J_\chi J_\chi^\dagger.              \tag{2}
\]

Theorem 1 below shows that even equality in (2), a full fixed midband,
positive transfer, odd sources and a strictly positive electric/magnetic
derivative Gram do not imply B<G, g0>b or R>0. This tests a considerably
stronger premise than merely giving both sources absolute norm bounds.

## 2. Exact four-state construction

Fix x=1/2 once and for all, let t>=12 be an integer, and set

\[
 T=\operatorname{diag}(1,x^2,x,x^3),\qquad
 \Pi=\operatorname{diag}(1,1,-1,-1).
\]

For real a,c with a^2+c^2=1, define, in the displayed even/odd split,

\[
 U=\begin{pmatrix}a&c\\-c&a\end{pmatrix},\quad
 J_\chi=\begin{pmatrix}0&U\\U^{\mathsf T}&0\end{pmatrix},\quad
 J_B=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\quad
 J_E=J_\chi-J_B.                                         \tag{3}
\]

Thus T>0 and [T,Pi]=0. The two complete sources are self-adjoint and odd,
and satisfy

\[
 J_\chi^2=J_B^2=I_4,\qquad \{J_\chi,\Pi\}=\{J_B,\Pi\}=0.   \tag{4}
\]

Both inequalities (2) are equalities, with no source rescaling. The only
nonzero transitions of these three sources have eigenvalue ratios 2 or 8.
Keep the SAME band for every t and every choice of a:

\[
 I=[\ell,h]=[\log2,3\log2].                              \tag{5}
\]

Every source transition is retained inside this fixed band. The original
H sum includes every state; diagonal/equal-energy entries happen to be zero
in this example, rather than being deleted. In particular
H_I(chi,chi)=c2 and mu=1. No choice of a narrower band is used.

For an unordered eigenvalue pair r>s, the full ordered trace (1) contributes

\[
 H:\ r^{2t}s^t+r^t s^{2t},\qquad
 Q:\ \sinh(\log(r/s))(r^{2t}s^t-r^t s^{2t}),              \tag{6}
\]

times the product of the corresponding source coefficients and 1/(N^3 Z).
This follows by subtracting the two original neighboring-time traces, not
by selecting a single thermal arc.

Let D=N^3 Z. Define the two disjoint complete matching sums

\[
\begin{aligned}
 q_n&=\frac34(x^t-x^{2t}+x^{7t}-x^{8t}),\\
 q_f&=\frac{63}{16}(x^{3t}-x^{6t})
       +\frac34(x^{4t}-x^{5t}),\\
 h_n&=x^t+x^{2t}+x^{7t}+x^{8t},\\
 h_f&=x^{3t}+x^{6t}+x^{4t}+x^{5t}.
\end{aligned}                                                    \tag{7}
\]

The subscript n denotes the diagonal block matching of J_B; it is not a
physical near-gap approximation. Both terms in each sum are present.
Direct full traces give

\[
\begin{aligned}
 DB&=q_n,& DG&=a^2q_n+c^2q_f,& DQ(\chi,B)&=a q_n,\\
 Dc_2&=a^2h_n+c^2h_f,& DR&=DG-aq_n.
\end{aligned}                                                    \tag{8}
\]

Here R=Q(E,chi)=A+C has exactly its #242 meaning. The two ordered mixed
terms obey DQ(E,B)=DQ(B,E)=(a-1)q_n and are not dropped. In particular

\[
 D^2\det\operatorname{Gram}_Q(E,B)=c^2q_nq_f>0
 \quad\text{when }|a|<1.                                \tag{9}
\]

Hence strict electric/magnetic Gram positivity does not repair (2).

## 3. Three consequences

Write y=x^t. Factoring the complete sums in (7) gives

\[
 z(y):=\frac{q_f}{q_n}
   =\frac{y^2(21+25y+21y^2)}{4(1+y^6)},\qquad
 5y^2<z(y)<6y^2 \quad (0<y\le2^{-12}).                  \tag{10}
\]

For the last elementary inequalities, 21+25y+21y^2<24 and
21>20(1+y^6) throughout the stated interval suffice.

**Theorem 1a: unbounded relative norm despite equal one-cut squares.**
Take (a,c)=(0,1), independent of t. Then B/G=1/z(y) diverges as t grows.
At t=12 its exact value is

\[
 \frac{4722366482869645213697}{1478173212540928}
 =3194731.471795556\ldots .
\]

This does NOT make the row negative: Q(chi,B)=0 and R/G=1 exactly.
This case is a required control separating failure of a sufficient relative
norm test from failure of actual row positivity.

**Theorem 1b: a fixed source with a negative row.**
Take (a,c)=(3/5,4/5), again independent of t. Then

\[
 \frac BG=\frac{25}{9+16z(y)},\qquad
 \frac RG=\frac{16z(y)-6}{9+16z(y)},\qquad
 -\frac23<\frac RG<-\frac12 \quad (t\ge12).               \tag{11}
\]

Indeed z>0 gives the left bound, and z<1/16 gives the right bound.
At t=12,

\[
 \frac RG=
 -\frac{28334175246446470627334}{42501321996598207578121}
 =-0.666665739214284\ldots ,
\quad
 \frac BG=
 \frac{118059162071741130342425}{42501321996598207578121}.
\]

Thus even a source family fixed as N changes obeys all the tested
one-cut, fixed-band and strict-Gram premises while its row is negative.
Since g0<=G/c2, B>G also proves b>g0 for this fixed band.

**Theorem 1c: no finite universal lower row ratio from these premises.**
Use the rational, explicitly N-dependent source

\[
 a=\frac{2y}{1+y^2},\qquad c=\frac{1-y^2}{1+y^2}.
\]

The band and transfer eigenvalues stay fixed. Equations (8),(10) imply

\[
 \lim_{t\to\infty} y^2\,\frac BG=\frac4{37},\qquad
 \lim_{t\to\infty} y\,\frac RG=-\frac8{37}.               \tag{12}
\]

To verify, G/B=[4y^2+(1-y^2)^2 z(y)]/(1+y^2)^2,
Q(chi,B)/B=2y/(1+y^2), and z/y^2 ->21/4.
At t=12 the exact negative ratio is

\[
 \frac RG=-\frac{79138691971612257285169985025}
                  {89475265018563178035956224}
 =-884.4756364252577\ldots .
\]

The unbounded family in (12) is not needed for the fixed-source negative
example in (11); its N dependence is disclosed.

## 4. The common-frequency data do not repair the comparison

The previous four-state example is not claimed to satisfy the full-source
frequency data imported in #239. The following distinct extension matches
exactly the two scalar frequency limits used in that endpoint argument.

For any fixed rational 0<x<1, add a complete odd two-state block with
T_0=diag(1,x) and J_chi,0=J_B,0=sigma_x to (3). This gives a six-state
positive transfer, complete parity split, and again J_chi^2=J_B^2=I_6.
Use the fixed source a=3/5,c=4/5 and fixed band
I=[u,3u], u=-log x. There is no source dependence on N.
Let y=x^t, and use (7) with 3/4 replaced by sinh(u) and
63/16 replaced by sinh(3u). Write q0=sinh(u)(y-y^2).
The FULL six-state trace gives, with its own D_6=N^3 Tr(T_6^N),

\[
\begin{aligned}
 D_6 G_6&=q_0+a^2q_n+c^2q_f,& D_6 B_6&=q_0+q_n,\\
 D_6 Q(\chi,B)&=q_0+aq_n,&
 D_6 R_6&=(a^2-a)q_n+c^2q_f .
\end{aligned}                                                     \tag{14}
\]

In particular

\[
 D_6^2\det\operatorname{Gram}_Q(E,B)
 =(1-a)^2q_0q_n+c^2q_f(q_0+q_n)>0.                    \tag{15}
\]

The two norm ratios have the nonzero limits

\[
 \lim_{t\to\infty}B_6/G_6=25/17,\qquad
 \lim_{t\to\infty}R_6/G_6=-3/17.                       \tag{16}
\]

To check all complete real source combinations, fix real lambda,nu, not
both zero, and let X=lambda chi+nu B. Its two lowest-gap transition
coefficients are lambda+nu and a lambda+nu. Their total square is

\[
 L(\lambda,\nu)=(\lambda+\nu)^2+(a\lambda+\nu)^2>0.      \tag{17}
\]

The associated 2-by-2 coefficient matrix has determinant (1-a)^2>0.
Every other term has an extra positive power of y; both thermal arcs and
the complete partition are retained. It follows directly that

\[
 \lim_{N\to\infty,\ 3\mid N}\frac{\log H_t(X,X)}N
       =\frac{\log x}{3},\qquad
 \lim_{N\to\infty}\frac{Q_t(X,X)}{H_t(X,X)}
       =\sinh(-\log x) .                              \tag{18}
\]

The polynomial spatial normalization N^-3 does not affect the first limit,
and Tr(T_6^N) tends to 2. This argument covers every nonzero fixed real
combination, including E and B, not just chi separately.

Taking x=2592/2593 makes the two numbers in (18) exactly the scalar values
imported in #239 at m=1/2592:

\[
 -\frac13\log(2593/2592),\qquad 5185/13442112.
\]

Nevertheless (16) is negative in its row ratio. At the exact rational
cutoff t=5184, N=15552, the checker certifies -1/5<R_6/G_6<-1/10 and
B_6/G_6>1 (decimal displays approximately -0.141072 and 1.426341).
It evaluates this finite auxiliary trace by its analytically derived exact
rational expression; it does not evaluate the Wilson integral at N=15552.

Thus the two common-source scalar frequency limits, even when combined
with equal source squares and full fixed-band support, do not determine
the missing relative amplitude/alignment. This extension does not match
or replace the Wilson transfer, gamma-zero readouts, Ward relations,
Pfaffian coefficients or other hypotheses of the physical frequency theorem.

## 5. All momenta, outputs and exterior legs

Take a direct sum of a copy of (3) at EVERY p in (Z/NZ)^3. Give it the
translation character of that p; the sources are block diagonal, so all
common momenta occur without identifying independent histories.
Take four output copies of the complete source. Both the numerator trace
and Z acquire the momentum multiplicity. Every H,Q acquires the output
multiplicity and original N^-3 factor; all ratios and signs above are
unchanged. This is an exact direct-sum identity. It does not model the
Wilson gauge physical Hilbert space or its spinor dynamics.

The full positive commutator identity imported from #239 is also checked:

\[
 Q(X,Y)=\frac1{4N^3Z}\sum_{j=0}^{t-1}\operatorname{Re}\operatorname{Tr}
 \left(C_X^\dagger T^{2t-3-j}C_YT^{t-3+j}
       +C_X^\dagger T^{2t-4-j}C_YT^{t-2+j}\right),
 \qquad C_X=[T,M_X].                                    \tag{13}
\]

Both powers are exterior propagators, and both displayed terms are kept.
The checker evaluates (1) independently of (7),(13). Omitting the second
term of (13), or either mixed term of the shifted square, changes the
tested answer. Ordinary one-cut norm equality cannot be pushed through
these noncommuting propagators.

## 6. What the obstruction does and does not establish

The proved obstruction concerns using (2) alone, even together with fixed
band support and strict Gram positivity, to obtain #242's relative supplier.
An order bound at the weighted commutator level, such as the complete
block comparison in operator_comparison.md, has stronger hypotheses and
is not contradicted. The examples do not certify or refute the actual
interacting Wilson inequality B<k H_I(chi,chi), any actual determinant
sign on P=0, a mass root, or a critical sequence.

The complete Clifford/current dynamics, the interacting gauge/Pfaffian
integral and the physical Ward constraint have not been assigned to these
auxiliary matrices. No finite check is extrapolated to those objects.
The actual next estimate remains a weighted source comparison, with both
boundary residuals paid, on the original same-mass candidate set.
