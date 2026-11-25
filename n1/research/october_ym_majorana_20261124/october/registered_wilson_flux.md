# Registered Wilson translation flux

Fix the pure gauge family $C$, the mixed Schwinger table $S$, the volume sequence $o.\mathrm{per}$, and the final witness $F$ with these data. Use the full-mesh ordered convergence for the same $C,S,o.\mathrm{per}$ as in `OctoberConstruction.lean`. The stress $T_{\mu\nu}=F.\mathrm{sector}.\mathrm{energy}(\mu,\nu)$ belongs to $S.\mathrm{Field}(4)$, where $\mu,\nu$ index the four standard Euclidean basis directions. [Stress and derivative data](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Spec/Closed.lean#L28-L47)

## The finite insertion

For a degree-$d$ quotient label $B$, take the source lift $v=S.\mathrm{representative}(d,B)$. At mesh $N$ and period $p$, write $M=C.\mathrm{factory}(d,N,p)$, $a_N=C.S.a(N)$ and $t_N=C.\mathrm{path}.\mathrm{levels}.\mathrm{clock}.\mathrm{threshold}(N)$. The frame $H=C.\mathrm{labels}.\mathrm{level}(d)$ has coordinate vectors $e_j=\mathrm{Pi.single}(j,1)$, and $D=C.\mathrm{localSection}(d)$ evaluates a coordinate vector on a translated lattice stencil. At site $z$ and link configuration $U$, linearity of $D.\mathrm{places}$ gives

$$
 C.O(N,p,v,z,U)=a_N^{-d}
 \sum_{\substack{j\in H.\mathrm{Index}\\\text{frame coordinates}}}
 (t_N^{-1})^{(H.\mathrm{grades}(j))_2}
 (M.\mathrm{terminal}^{-1} v)(j)\,D.\mathrm{places}(e_j,z,U).
$$

For $N\ge C.\mathrm{ref}(d)$ the reference coordinate is exactly
$(M.\mathrm{entries}(C.\mathrm{ref}(d),M.\mathrm{terminal}^{-1}v)).x=v$.
Thus the formula uses the complete finite mixing vector, including entries of lower grade. [Cutoff calibration](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Source/Construction.lean#L38-L68) · [Cylinder](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Source/Insertion.lean#L73-L88) · [Grade powers](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Labels/Reference.lean#L58-L66) · [Stencil evaluation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Source/Local.lean#L103-L114)

The mean $m=\mathrm{Trace.meanExact}(F)$ is the selected-phase one-point value of the uncentered trace. For the centered trace $\Theta=\mathrm{Trace.traceField}(F)$ use the raw lift

$$
 v_\Theta=
 \sum_{\substack{\mu=0,\ldots,3\\\text{Euclidean orthonormal frame}}}
 S.\mathrm{representative}(4,T_{\mu\mu})-m\, C.\mathrm{refUnit}(4).
$$

Applying $S.\mathrm{project}(4)$ gives $\Theta$, since projection is linear, each chosen section is a right inverse, and the reference unit projects to the quotient unit. Pointwise for every $N\ge C.\mathrm{ref}(4)$,

$$
 C.O(N,p,v_\Theta,z,U)=
 \sum_{\substack{\mu=0,\ldots,3\\\text{Euclidean orthonormal frame}}}
 C.O(N,p,S.\mathrm{representative}(4,T_{\mu\mu}),z,U)-m .
$$

This follows from $C.O(N,p,C.\mathrm{refUnit}(4),z,U)=1$. The selected phase has $\langle\Theta\rangle=0$. The Wilson limits below evaluate $S$ and use the mixed-table Ward law. [Right inverse and quotient unit](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Null.lean#L87-L100) · [Cutoff unit and linearity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Source/Construction.lean#L100-L119) · [Trace definition](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Fields.lean#L37-L39) · [Centering](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Center.lean#L42-L54)

## The smeared Ward residual

For a list of $h$ registered fields $q=(q_0,\ldots,q_{h-1})$ take their raw lifts $v_i$ as above, using the displayed lift for $\Theta$ if desired. For a smooth compactly supported test $f$ on the configuration space of $h$ distinct points, the source's finite Wilson smear is

$$
 \mathrm{smears}(C,N,p;q,f)=a_N^{4h}
 \sum_{\substack{r:\{0,\ldots,h-1\}\to\mathrm{Site}(C.\mathrm{side}(N,p))\\\text{lattice site tuples}}}
 f(C.S.\mathrm{place}\circ r)
 \int \prod_{i=0}^{h-1} C.O(N,p,v_i,r_i,U)\,d\mu_{C.\mathrm{beta}(N,p)}(U).
$$

For the plaquette holonomy $U_P$ in the matrix representation of dimension $g.n+1$,

$$
 d\mu_\beta(U)=
 \frac{e^{-\beta E(U)}\,d\mathrm{Haar}(U)}
 {\int e^{-\beta E(U')}\,d\mathrm{Haar}(U')},\qquad
 E(U)=\sum_{\substack{P\in\mathrm{Face}\\\text{lattice plaquettes}}}
 \left(1-\frac{\operatorname{Re}\operatorname{tr} U_P}{g.n+1}\right).
$$

Here Haar is product Haar probability on links. For the defining $SU(2)$ representation the coefficient multiplying $2-\operatorname{Re}\operatorname{tr} U_P$ is $\beta/2$. A proposed bare plaquette representative for the stress requires a separate matching of its insertions to the calibrated cylinder above. [Lattice smear](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/Limits.lean#L24-L35) · [Wilson product](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/LatticeFamily.lean#L68-L72) · [Gauge normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L117) · [Normalized law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean#L74-L99) · [Committee trace conversion](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/LGTWilsonBridge.lean#L66-L85)

Take a central field $B\in S.\mathrm{Field}(d)$, $n$ spectator fields $q$, and a smooth compactly supported complex joint test $f(x_0,\ldots,x_n)$ supported on distinct points. Fix one real $\chi\in C_c^\infty(\mathbb R^4)$ for which every central coordinate in $\operatorname{supp} f$ lies in the open plateau $\chi=1$ and every spectator coordinate there lies outside $\operatorname{supp}\chi$. For each $\mu$, put $f_\mu(y,x)=(\partial_\mu\chi)(y)f(x)$. The central and spectator projections of $\operatorname{supp} f$ are compact and disjoint from $\operatorname{supp}\partial_\mu\chi$. Thus $f_\mu$ has compact support on distinct $(n+2)$-tuples, and $\partial_{x_0^\nu} f$ has compact support on distinct $(n+1)$-tuples. [Admissible windows and signed shell](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Stress.lean#L72-L95)

With $p_k=o.\mathrm{per}(k)$ the following finite Wilson residual has ordered limit zero for each fixed $\nu$:

$$
 \lim_{k\to\infty}\lim_{N\to\infty}
 \left[
 \sum_{\substack{\mu=0,\ldots,3\\\text{Euclidean orthonormal frame}}}
 \mathrm{smears}(C,N,p_k;(T_{\mu\nu},B,q),f_\mu)
 -\mathrm{smears}(C,N,p_k;(B,q),\partial_{x_0^\nu} f)
 \right]=0.
$$

Indeed, write $\langle\cdots\rangle_S$ for the separated kernels of the mixed table. The stress law and its derivative law give, at each $x\in\operatorname{supp} f$,

$$
 \begin{aligned}
 -\sum_{\substack{\mu=0,\ldots,3\\\text{Euclidean orthonormal frame}}}
 \int d^4y\,(\partial_\mu\chi)(y)
   \langle T_{\mu\nu}(y) B(x_0)q\rangle_S
 &=\langle (\partial_\nu B)(x_0)q\rangle_S\\
 &=\partial_{x_0^\nu}\langle B(x_0)q\rangle_S .
 \end{aligned}
$$

Multiply by $f$ and integrate in $x$. Smoothness on the compact separated supports allows Fubini, and integration by parts in $x_0^\nu$ gives

$$
 \begin{aligned}
 \sum_{\substack{\mu=0,\ldots,3\\\text{Euclidean orthonormal frame}}}
 \int d^4y\,dx\, f_\mu(y,x)\langle T_{\mu\nu}(y)B(x_0)q\rangle_S
 &=-\int dx\, f(x)\langle (\partial_\nu B)(x_0)q\rangle_S\\
 &=\int dx\,(\partial_{x_0^\nu} f)(x)\langle B(x_0)q\rangle_S .
 \end{aligned}
$$

The ordered convergence theorem takes each of the five finite smears to its displayed integral. For each period suitable for all five tests, take the full $N\to\infty$ limit first. The common set of suitable periods contains all sufficiently late $p_k$, so the finite sum and difference converge again as $k\to\infty$. Descent of separated kernels through $S.\mathrm{project}$ gives the same result for any fixed raw lifts of these same quotient labels. Setting $B=\Theta$ uses the pointwise subtraction above and the degree-five field $\partial_\nu\Theta$. [Mixed derivative](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Differential.lean#L61-L65) · [Kernel descent](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Lift.lean#L58-L72) · [Separated integrability](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Euclid/Window.lean#L19-L34) · [Iterated limits](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/Orders.lean#L59-L65)

The accompanying Lean file proves the finite frame expansion, raw projection, exact cutoff centering, and convergence of the registered derivative insertion to the mixed-table shell integral. The five-smear residual uses the integration by parts above.
