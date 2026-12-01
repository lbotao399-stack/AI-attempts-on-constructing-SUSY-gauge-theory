# The actual unhit gauge: E08, the given tree, and the macro predictor bounds

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Date: 25 November 2026.
Project input: `682f6360f0271a86f725d44f710d76970e974520`.
Committee source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.
Original source:
`OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit expands the actual `Work.E08.stitches_of_shell` and
`Work.E02.answer` producers. It also expands their axial slab,
macro-gauge, route-counting and predictor-cost calculations. Every
group-valued field, frame tag, predictor tag and tree is retained.
The nonlinear `Pressure.cluster` estimate is used at its exact
contract; its direct proof was read, but its nearest-point analytic
supplier is not independently reproduced here. Source inspection and
the registry checks are separate from compiler replay.

## 1. Exact output and order of choices

For the source group `G : Gauge` and sides `c,f : Side`,
`S : StepData c f` fixes one blocking step, with
\[
f.\mathrm{val}=c.\mathrm{val}\,S.\mathrm{patch}.L.\mathrm{val}.
\]
The fine and coarse fields are `U : Config G f` and
`V : Config G c`. The full tag array `k : S.Choices` contains
the frame tags and predictor tags. `F : Forest S.ratio` is the
given tree family. The source `T : Tube G S` contains the
quadratic work data and `A : Stores S` contains the finite fine-face,
coarse-bond and flag records. The real variable `x` is the scale
parameter. The actual tree-slice condition is
\[
\forall e\in F.\mathrm{trunks},\qquad U(e)=1.
\]
The source does not replace `F` during the argument.
[Step and tags][block] · [Actual trees][pines]

For a fixed `P : Teller G`, blocking side `L : Side`, and
`W>0`, the output `Stitches P L W` is exactly
\[
\begin{gathered}
\exists C>0,\quad
\text{for all sufficiently large }x,\quad
\forall c,f,S,T,F,A,U,k,V,\\
S.\mathrm{patch}.L=L,\quad
100(1+\operatorname{radiusB}(x))\leq c.\mathrm{val},\quad
P.\mathrm{Funds}(S,T),\\
\operatorname{SliceSet}(S,F,U),\quad
\operatorname{Plot}(A,U,k,V,x,W)\\
\Longrightarrow\quad
\forall p\in A.\mathrm{outs}(x),\
p\notin A.\mathrm{hit}(U,S.\mathrm{prediction}(U,k),V,x),\\
\exists z:\operatorname{Site}(c)\to G.\mathrm{El},
\end{gathered}
\]
such that, for every actual coarse and fine bond,
\[
\begin{aligned}
\operatorname{separation}(p.1,i.1)
&\leq\left\lfloor\frac{2\operatorname{radiusB}(x)}5\right\rfloor\\
&\Longrightarrow
G.\mathrm{chord}(\operatorname{gauge}(z,V)(i))
\leq
C\operatorname{radiusB}(x)^{10}\operatorname{largeT}(G,x,L),\\
\operatorname{separation}(p.1,S.\mathrm{ratio.parent}(i.1))
&\leq\left\lfloor\frac{2\operatorname{radiusB}(x)}5\right\rfloor\\
&\Longrightarrow
G.\mathrm{chord}
(\operatorname{gauge}(z\circ S.\mathrm{ratio.parent},U)(i))
\leq
C\operatorname{radiusB}(x)^{10}\operatorname{largeT}(G,x,L).
\end{aligned}
\tag{1}
\]
A single \(z\) works for both fields at the specified anchor \(p\).
The existential gauge is chosen after \(p\); the statement does not
require one gauge for every unhit anchor simultaneously.
The constant precedes the scale tail and every physical period and
field. It is a constant at fixed `G,P,L,W`.
[Exact interface][energy] · [Serving domain][seeds]

## 2. The axial box estimate, including its factor 16

### 2.1 Complete edges and faces

In `Branch/Slide.lean`, `X : Finset Cover` is a finite set
of cover sites and `U : CoverConfig G` is the whole group-valued
link field. The source defines
\[
\begin{aligned}
\operatorname{perEdge}(X,U,x,i)
&=
\begin{cases}
G.\mathrm{chord}(U(x,i)),&x+\operatorname{step}(i)\in X,\\
0,&x+\operatorname{step}(i)\notin X,
\end{cases}\\
\operatorname{edges}(X,U)
&=\sum_{x\in X}\sum_{i:\operatorname{Axis}}
   \operatorname{perEdge}(X,U,x,i),\\
\operatorname{face}(X,U,x,p)
&=
\begin{cases}
G.\mathrm{chord}(\operatorname{faceValue}(U,(x,p))),
 &\text{every visited site of the plaquette lies in }X,\\
0,&\text{otherwise},
\end{cases}\\
\operatorname{field}(X,U,x)&=\sum_{p:\operatorname{PlaqAxes}}
                       \operatorname{face}(X,U,x,p),\\
\operatorname{faces}(X,U)&=\sum_{x\in X}\operatorname{field}(X,U,x).
\end{aligned}
\tag{2}
\]
These quantities are nonnegative, and
\[
\operatorname{faces}(X,\operatorname{gauge}(H,U))
=\operatorname{faces}(X,U).
\tag{3}
\]
Only plaquettes entirely inside the finite set are included.
[Full definitions and gauge identity][slide]

The geometric axis type has four elements. The source
\(\operatorname{PlaqAxes}=\{(i,j):\operatorname{Axis}\times
\operatorname{Axis}\mid i<j\}\), so
\[
|\operatorname{PlaqAxes}|=\frac{4\cdot3}{2}=6.
\tag{4}
\]
This counts geometric plaquette orientations; no color field is
expanded. [Plaquette index][faces]

### 2.2 One slab step and its telescoping cost

The source \(\operatorname{layers}(r)\) is the integer interval
\([-r,r]\), of cardinality \(2r+1\). The finite set
\(\operatorname{slab}(r,o,l)\) consists of the sites in
\(\operatorname{box}(r)\) with the axes outside the source list
\(l\) fixed to their values at \(o\).
When \(j\notin l\), the slabs with pinned value
\(z\in\operatorname{layers}(r)\) partition
\(\operatorname{slab}(r,o,l++[j])\).
[Exact finite partition][foliation]

The source `variation` assumes that the two \(j\)-links on
opposite sides of the tested plaquette equal the group identity.
The plaquette word then gives
\[
\left|
G.\mathrm{chord}(U(x+\operatorname{step}(j),i))
-
G.\mathrm{chord}(U(x,i))
\right|
\leq
G.\mathrm{chord}
(\operatorname{travel}(U,x,\operatorname{square}(i,j))).
\tag{5}
\]
The source `squares` pays this by the complete
\(\operatorname{field}(X,U,x)\) when all four corners lie in \(X\).
Summing the four geometric directions gives the exact factor \(4\)
in `slide_le`:
\[
\begin{aligned}
&\left|
\operatorname{edges}(\operatorname{slab}(r,\operatorname{update}(o,j,z+1),l),U)
-
\operatorname{edges}(\operatorname{slab}(r,\operatorname{update}(o,j,z),l),U)
\right|\\
&\qquad\leq
4\sum_{x\in\operatorname{slab}(r,\operatorname{update}(o,j,z),l)}
\operatorname{field}(\operatorname{slab}(r,o,l++[j]),U,x).
\end{aligned}
\tag{6}
\]
For any two allowed pinned levels, `window_le` telescopes these
successor differences. The intermediate half-open integer interval
is a subset of \(\operatorname{layers}(r)\), so every intermediate
slice is charged once:
\[
\begin{aligned}
&\left|
\operatorname{edges}(\operatorname{slab}(r,\operatorname{update}(o,j,z),l),U)
-
\operatorname{edges}(\operatorname{slab}(r,\operatorname{update}(o,j,u),l),U)
\right|\\
&\qquad\leq4\operatorname{faces}(\operatorname{slab}(r,o,l++[j]),U).
\end{aligned}
\tag{7}
\]
There is no additional factor equal to the distance between the pinned
levels. The full slice sum already accounts for those levels.
[Successor and window proof bodies][slide]

### 2.3 The root chosen by the source induction

For the source list \(l\), field \(U\), and cover points \(p,x\),
\[
\operatorname{traveller}(l,U,p)(x)
=
\operatorname{travel}(U,p,\operatorname{axisRoute}(p,x,l)).
\]
If \(l\) has no repeated axes and \(j\notin l\), the appended-route
gauge makes every internal \(j\)-link exactly one. The source
`vertical` proves this using the complete route concatenation and
`carry_succ`. [Actual axial gauge][pick]

In `existence`, the source chooses a level minimizing
\[
f(z)=
\operatorname{faces}(\operatorname{slab}(r,\operatorname{update}(o,j,z),l),U).
\]
Its actual minimum and `faces_pins` give
\[
(2r+1)f(z)
\leq
\sum_{u\in\operatorname{layers}(r)}f(u)
\leq
\operatorname{faces}(\operatorname{slab}(r,o,l++[j]),U).
\tag{8}
\]
The inductive axial gauge on the selected slice has edge cost at most
\[
4l.\mathrm{length}(2r+1)f(z).
\]
The exact `total_slab` estimate, obtained from (7), is
\[
\begin{aligned}
&\operatorname{edges}
(\operatorname{slab}(r,o,l++[j]),
 \operatorname{gauge}(\operatorname{traveller}(l++[j],U,p),U))\\
&\leq
(2r+1)
\left[
4l.\mathrm{length}(2r+1)f(z)
+
4\operatorname{faces}(\operatorname{slab}(r,o,l++[j]),U)
\right]\\
&\leq
4(l.\mathrm{length}+1)(2r+1)
\operatorname{faces}(\operatorname{slab}(r,o,l++[j]),U).
\end{aligned}
\tag{9}
\]
The zero-axis case has no internal edges. Induction therefore gives,
for every duplicate-free list \(l\) and \(o\in\operatorname{box}(r)\),
an actual root in the slab with
\[
\operatorname{edges}
(\operatorname{slab}(r,o,l),
 \operatorname{gauge}(\operatorname{traveller}(l,U,p),U))
\leq
4l.\mathrm{length}(2r+1)\operatorname{faces}(\operatorname{slab}(r,o,l),U).
\tag{10}
\]
Taking all four axes makes the slab the whole box and gives
\[
\boxed{
\operatorname{edges}(\operatorname{box}(r),\operatorname{gauge}(H,U))
\leq16(2r+1)\operatorname{faces}(\operatorname{box}(r),U).
}
\tag{11}
\]
This holds for an arbitrary cover field. No small-curvature hypothesis
is used in the axial existence proof. [Complete induction][pick]

## 3. Descending the cover gauge to the original torus

The source `faces_expand_le` assumes \(q\geq0\) and bounds every
physical plaquette rooted at a wrapped point of the cover box by \(q\).
The full box has \((2r+1)^4\) sites, so
\[
\operatorname{faces}(\operatorname{box}(r),\operatorname{expandAt}(o,U))
\leq
(2r+1)^4|\operatorname{PlaqAxes}|q
=
6(2r+1)^4q.
\tag{12}
\]
Boundary plaquettes absent from (2) contribute zero, and wrapped copies
are still counted with their cover multiplicity. [Count][fill]
· [Actual expansion estimate][e08]

For `axial_patch`, the exact hypotheses are
\[
d+1\leq r,\qquad 2r<n.\mathrm{val},\qquad q\geq0,
\]
and
\[
\operatorname{separation}(o,y)\leq r
\Longrightarrow
\forall p:\operatorname{PlaqAxes},\quad
\operatorname{toll}(U,(y,p))\leq q.
\]
The source first obtains a cover gauge \(H\) from (11), then defines
the physical gauge
\[
z(y)=H(\operatorname{lift}(y-o)).
\tag{13}
\]
The strict period bound implies
\[
z(\operatorname{wrap}(n,x)+o)=H(x)
\qquad(x\in\operatorname{box}(r)).
\tag{14}
\]
For a tested bond \(b\), the source lift
\(x=\operatorname{lift}(b.1-o)\) lies in \(\operatorname{box}(d)\).
Both \(x\) and \(x+\operatorname{step}(b.2)\) therefore lie in
\(\operatorname{box}(r)\). Equation (14) identifies the complete
gauged bond with one term of the nonnegative edge sum. Combining
(11) and (12) gives
\[
\boxed{
\operatorname{separation}(o,b.1)\leq d
\Longrightarrow
G.\mathrm{chord}(\operatorname{gauge}(z,U)(b))
\leq
16(2r+1)^5|\operatorname{PlaqAxes}|q
=
96(2r+1)^5q.
}
\tag{15}
\]
This is an equality of the required reads followed by an inequality;
the physical period and field remain the original ones.
[Full descent proof][e08]

## 4. Synchronizing the actual frame tag with a common macro gauge

This section uses the local `P : Patch` and
`K : KernelChoices` of `Pressure/Gauge.lean`.
The chosen frame is the source's actual
\[
P.\mathrm{frame}(K,U,t)=
\begin{cases}
P.\mathrm{selected}(U),&P.\mathrm{usesMin}(K,U),\\
(P.\mathrm{axial}(U,t)(P.\mathrm{center}))^{-1}
P.\mathrm{axial}(U,t),&\text{otherwise}.
\end{cases}
\tag{16}
\]
On the second branch, positive `P.frameMass K U t` implies
\(t\in P.\mathrm{eligible}(K,U)\), hence the exact axial edge
receipt for that tag. This is a pointwise statement about the actual
tag, with no averaging of tags. [Branch definitions][patch]

### 4.1 Full route counting

The route source uses endpoint-pair permutations to exchange already
traversed axes. Its exact `marginal` and `slidings` equalities
count each endpoint pair and each height once. The straight-path
bound includes both signs of the integer displacement, with the
negative case obtained by reversing the path. Applying those
identities one axis at a time gives
\[
\begin{aligned}
&\sum_{x\in\operatorname{box}(r)}
 \sum_{y\in\operatorname{box}(r)}
G.\mathrm{chord}
(\operatorname{travel}(U,x,\operatorname{axisRoute}(x,y,l)))\\
&\qquad\leq
l.\mathrm{length}\,|\operatorname{box}(r)|(2r+1)
\operatorname{edges}(\operatorname{box}(r),U).
\end{aligned}
\tag{17}
\]
At the patch and four axes this becomes
\[
\sum_{x:P.\mathrm{Points}}\sum_{y:P.\mathrm{Points}}
G.\mathrm{chord}(\operatorname{travel}(U,x.\mathrm{val},
              \operatorname{route}(x.\mathrm{val},y.\mathrm{val},o)))
\leq
4|P.\mathrm{Points}|(2P.\mathrm{radius}+1)
\operatorname{edges}(P.\mathrm{sites},U).
\tag{18}
\]
The proof counts ordered endpoint pairs. An intersection estimate
without those multiplicities would not supply this formula.
[Route proof bodies][route] · [Patch specialization][gauge]

The source \(\operatorname{avg}\) is the finite arithmetic average.
For its \(\operatorname{Road.pairs}(P,U)\), the whole path is the
pair entry, and the actual double average of its chord is
\(\operatorname{mean}\). Thus `Road.revenue` divides (18) by
the exact point cardinalities and averages over all orders:
\[
|P.\mathrm{Points}|\,
\operatorname{mean}(\operatorname{Road.pairs}(P,U))
\leq
4(2P.\mathrm{radius}+1)\operatorname{edges}(P.\mathrm{sites},U).
\tag{19}
\]
[Average normalization][center] · [Revenue body][gauge]

### 4.2 The supplied nonlinear clustering estimate

The one nonlinear estimate used here is the precise
`Pressure.cluster` contract. The source `A : Pairs n L G`
has finite nonempty index and order types, identity self entries and
the stated inverse symmetry. The source `A.Solves h` means that
\(h\) globally minimizes its full finite pair cost. The contract is
\[
\exists C>0,\quad
\forall n,L,A,h,\quad
A.\mathrm{Solves}(h)
\Longrightarrow
\exists y:G.\mathrm{El},\quad
\operatorname{avg}_{i}G.\mathrm{chord}(h(i)y^{-1})
\leq C\,\operatorname{mean}(A).
\tag{20}
\]
Here \(C\) is chosen from \(G\) before the two finite index sets.
These are the local binders of `Single.lean`; \(L\) in (20)
is the finite order type, not a blocking side.

The direct body derives a pair-energy estimate and a bound comparing
feedback with the full centroid, then uses
`Gauge.nearest_approximate` and
`Pairs.self_consistent`. Its nearest-point analytic calculation
is retained as a supplier boundary in this unit. Formula (20), with
its complete quantifier order, is the exact input consumed below.
[Inspected cluster body][single] · [Pair contracts and feedback][synchronize]
· [Nearest-point supplier][nearest]

### 4.3 Both native frame branches

On the minimizing branch, `Road.strips` proves that the actual
field
\[
x\longmapsto
P.\mathrm{frame}(K,U,t)(x)\,(H(x.\mathrm{val}))^{-1}
\]
solves the full pair problem built from \(\operatorname{gauge}(H,U)\).
It uses the actual global minimum from \(P.\mathrm{min\_exists}\)
and the invariance of the pair cost under a common left factor.
Applying (20) and then (19) supplies the exact coefficient \(4C\)
in front of
\[
(2P.\mathrm{radius}+1)\operatorname{edges}
(P.\mathrm{sites},\operatorname{gauge}(H,U)).
\tag{21}
\]

On the fallback branch, the source `risks` identity pays the pure
gauge discrepancy by both actual edge sums. In this source lemma
`K,H : Cover → G.El` are gauge maps; the local `K` is separate
from the kernel-choice binder in (16):
\[
\begin{aligned}
&\operatorname{edges}
(X,\operatorname{gauge}(x\mapsto K(x)H(x)^{-1},1))\\
&\qquad\leq
\operatorname{edges}(X,\operatorname{gauge}(K,U))
+
\operatorname{edges}(X,\operatorname{gauge}(H,U)).
\end{aligned}
\tag{22}
\]
The normalized axial gauge of the actual tag has the same edge
cost as its unnormalized traveller, by conjugation invariance.
Eligibility pays that cost by
\[
K.\mathrm{axial\_factor}
(2P.\mathrm{radius}+1)\operatorname{faces}(P.\mathrm{sites},U).
\]
A point with no greater than average route cost exists. Equation (18)
then bounds the complete discrepancy sum by \(4\) times the same
two-term budget.

The source therefore returns
\[
A=\max(4C,4)>0
\tag{23}
\]
and, for every actual \(P,K,t,U,H\) with positive frame mass, a
group element \(c\) satisfying
\[
\begin{aligned}
&\sum_{x:P.\mathrm{Points}}
G.\mathrm{chord}
\left(c^{-1}P.\mathrm{frame}(K,U,t)(x)(H(x.\mathrm{val}))^{-1}\right)\\
&\leq
A(2P.\mathrm{radius}+1)
\left[
\operatorname{edges}(P.\mathrm{sites},\operatorname{gauge}(H,U))
+
K.\mathrm{axial\_factor}(2P.\mathrm{radius}+1)
\operatorname{faces}(P.\mathrm{sites},U)
\right].
\end{aligned}
\tag{24}
\]
The common \(A\) precedes every patch, kernel choice, tag and field.
[Both branches and final synchronization][gauge]

## 5. One macro gauge, all neighboring actual frames

The source geometric definitions are
\[
\begin{aligned}
\operatorname{macroR}(P)&=P.\mathrm{radius}+4P.L.\mathrm{val},\\
\operatorname{plank}(x,y)&=\operatorname{wrap}(c,y)+x,\\
\operatorname{centerRoot}(P,y)&=P.L.\mathrm{val}\mathbin{\bullet}y,\\
\operatorname{port}(S,x,U)&=
\operatorname{faces}\left(
\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch})),
\operatorname{expandAt}(S.\mathrm{ratio.embed}(x),U)\right).
\end{aligned}
\tag{25}
\]
The source \(\operatorname{usable}(S,U,x,t)\) requires positive
mass for the actual frame tag at every
\(\operatorname{plank}(x,y)\) with \(y\in\operatorname{box}(2)\).
It does not require a positive joint density away from those sites.
[Definitions and translations][cost]

In `planting G K j`, the constants are selected before all
blocking sides and periods. Its source-local real
\(L=2(j+3+4)+1=2j+15\) can be eliminated from the returned formulas:
\[
\boxed{
D=16(2j+15),\qquad
C=A(2j+15)^2(16+K.\mathrm{axial\_factor}).
}
\tag{26}
\]
The \(A\) here is the universal synchronization constant in (23).
The equalities in (26) are the exact simplification of
\(D=4\cdot4L\) and
\(C=AL(D+K.\mathrm{axial\_factor}L)\), with the local \(L\)
from `planting`.

For any applicable step with \(S.\mathrm{kernel}=K\),
\(S.\mathrm{patch}.J=j\), and actual usable \(t\), apply (11) to
the entire macro box. The source `carries` inequality gives
\[
2\operatorname{macroR}(S.\mathrm{patch})+1
\leq
(2j+15)S.\mathrm{patch}.L.\mathrm{val}.
\tag{27}
\]
The resulting single cover gauge \(H\) therefore obeys
\[
\begin{aligned}
&\operatorname{edges}
\left(\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch})),
\operatorname{gauge}(H,\operatorname{expandAt}(S.\mathrm{ratio.embed}(x),U))\right)\\
&\qquad\leq
D\,S.\mathrm{patch}.L.\mathrm{val}\operatorname{port}(S,x,U).
\end{aligned}
\tag{28}
\]

For each \(y\in\operatorname{box}(2)\), all sites of the translated
frame patch lie inside this same macro box. The source
`levels` and `translator` identify its exact field and exact
gauge with the restrictions used in (24). The source `spread`
bounds both translated sums by the macro sums. Applying (24) gives
one \(p(y)\in G.\mathrm{El}\) with
\[
\begin{aligned}
&\sum_{i:S.\mathrm{patch.Points}}
G.\mathrm{chord}\left(
p(y)^{-1}S.\mathrm{frames}(U,t.1)(\operatorname{plank}(x,y))(i)
\left(H(i.\mathrm{val}+\operatorname{centerRoot}(S.\mathrm{patch},y))\right)^{-1}
\right)\\
&\qquad\leq
C\bigl(S.\mathrm{patch}.L.\mathrm{val}\bigr)^2
\operatorname{port}(S,x,U).
\end{aligned}
\tag{29}
\]
The sum in (29) is the source \(\operatorname{pad}(S,C,H,x,y,U,p(y),t)\)
contract. The proof chooses a whole map \(p:\operatorname{Cover}\to
G.\mathrm{El}\), assigning one outside the tested box. The same
\(H\) is used for every \(y\). There is no factor
\(|\operatorname{box}(2)|=5^4=625\), because (29) is a separate
bound at each \(y\), not a sum over \(y\).
[Full planting proof][cost] · [Translated-sum proof][macro]

## 6. Exact selector weight and both predictor branches

### 6.1 The \(L^{-4}\) selector factor

The patch's \(\operatorname{weight}\) is the \(P.J\)-fold
convolution of the uniform weight on
\(\operatorname{box}(\lfloor P.L.\mathrm{val}/2\rfloor)\).
The block side is odd. Therefore
\[
|P.\mathrm{Small}|
=
\left(2\left\lfloor\frac{P.L.\mathrm{val}}2\right\rfloor+1\right)^4
=
(P.L.\mathrm{val})^4.
\]
Fixing all roll entries except the first, at most one first entry
can produce a specified total \(x\). The source `light` exchanges
the first entry with the remaining tuple before counting. Hence
\[
\begin{aligned}
P.\mathrm{weight}(x)
&\leq
\frac{|P.\mathrm{Small}|^{P.J-1}}
     {|P.\mathrm{Small}|^{P.J}}\\
&=
\frac{(P.L.\mathrm{val})^{4(P.J-1)}}
     {(P.L.\mathrm{val})^{4P.J}}
=
(P.L.\mathrm{val})^{-4},
\end{aligned}
\qquad
P.\mathrm{weight}(x)(P.L.\mathrm{val})^4\leq1.
\tag{30}
\]
The positive side and \(P.J\geq4\) justify the cancellation.
The source also has
\(\sum_xP.\mathrm{weight}(x)=1\) and nonnegative weights.
[Weight definition][patch] · [Conditional counting proof][macro]

### 6.2 The actual predictor estimate

In `price_query`, the original binders are
\(P:\mathrm{Patch}\), \(K:\mathrm{KernelChoices}\),
\(Y:P.\mathrm{Connector}(G)\), \(t:P.\mathrm{Points}\), and
\(x,y:G.\mathrm{El}\). The source proves, for every such actual tag,
\[
\boxed{
G.\mathrm{chord}(x^{-1}P.\mathrm{predict}(K,Y,t)y)
\leq
2\max(1,K.\mathrm{predictor\_cut}^{-1})
\sum_iP.\mathrm{weight}(i)\,
G.\mathrm{chord}(x^{-1}Y(i)y).
}
\tag{31}
\]

On \(\operatorname{usesBest}\), the source mean
\(m=\sum_iP.\mathrm{weight}(i)\mathbin{\bullet}G.\mathrm{mat}(Y(i))\)
satisfies
\[
\begin{aligned}
\|m-G.\mathrm{mat}(xy^{-1})\|
&\leq
G.\mathrm{colorScale}
\sum_iP.\mathrm{weight}(i)G.\mathrm{chord}(x^{-1}Y(i)y),\\
\|G.\mathrm{mat}(P.\mathrm{best}(Y))-G.\mathrm{mat}(xy^{-1})\|
&\leq
2\|m-G.\mathrm{mat}(xy^{-1})\|.
\end{aligned}
\tag{32}
\]
The second line follows from the exact minimizing property
\(\|m-G.\mathrm{mat}(P.\mathrm{best}(Y))\|
\leq\|m-G.\mathrm{mat}(xy^{-1})\|\).
It is equivalent to the actual weighted price minimization by
`Branch.min_iff`. Dividing by the positive color normalization
gives (31) with factor \(2\), then its displayed larger factor.

On the other branch, global minimization of
\(P.\mathrm{best}(Y)\), together with failure of the strict
\(\operatorname{usesBest}\) test, gives
\[
\begin{aligned}
K.\mathrm{predictor\_cut}
&\leq P.\mathrm{bondCost}(Y,P.\mathrm{best}(Y))\\
&\leq P.\mathrm{bondCost}(Y,xy^{-1})\\
&\leq
\sum_iP.\mathrm{weight}(i)G.\mathrm{chord}(x^{-1}Y(i)y).
\end{aligned}
\tag{33}
\]
The final step uses
\(2G.\mathrm{price}(u)=G.\mathrm{chord}(u)^2\) and
\(0\leq G.\mathrm{chord}(u)\leq2\).
For the actual output \(Y(t)\),
\[
G.\mathrm{chord}(x^{-1}Y(t)y)
\leq2
\leq
2K.\mathrm{predictor\_cut}^{-1}
\sum_iP.\mathrm{weight}(i)G.\mathrm{chord}(x^{-1}Y(i)y),
\]
which completes (31). Neither branch replaces the predictor by its
weighted average. [Both branches][macro] · [Exact minimization identity][center]

### 6.3 The exact \(L^{-2}\) predictor-bond cost

Use the local binders of `indicated`:
the two pad costs are \(K,T\), with \(T\) the macro edge coefficient.
Here \(K\) is a real pad coefficient, not the kernel-choice binder
of (31). The endpoints are \(\xi,\eta:G.\mathrm{El}\), the source
coarse displacement is \(y\in\operatorname{box}(2)\), and
\(l=S.\mathrm{patch}.L.\mathrm{val}>0\).
The actual connector is \(\operatorname{S.connector}(U,t.1)
(\operatorname{plank}(x,y),a)\).

The exact source-local functions in `indicated` are
\[
\begin{aligned}
f(i)
&=\xi^{-1}S.\mathrm{frames}(U,t.1)(\operatorname{plank}(x,y))(i)
\left(H(i.\mathrm{val}+\operatorname{centerRoot}(S.\mathrm{patch},y))\right)^{-1},\\
g(i)
&=\eta^{-1}S.\mathrm{frames}(U,t.1)
   (\operatorname{plank}(x,y+\operatorname{step}(a)))(i)\\
&\qquad\cdot
\left(H(i.\mathrm{val}+\operatorname{centerRoot}
(S.\mathrm{patch},y+\operatorname{step}(a)))\right)^{-1},\\
d(i)
&=G.\mathrm{chord}\!\left(
\operatorname{travel}\!\left(
\operatorname{gauge}\!\left(H,
\operatorname{expandAt}(S.\mathrm{ratio.embed}(x),U)\right),
i.\mathrm{val}+\operatorname{centerRoot}(S.\mathrm{patch},y),
\operatorname{straight}(a,S.\mathrm{patch}.L.\mathrm{val})
\right)\right).
\end{aligned}
\]
The complete group identity is
\[
\begin{aligned}
&\xi^{-1}S.\mathrm{connector}(U,t.1)
(\operatorname{plank}(x,y),a)(i)\eta\\
&=f(i)\,
\operatorname{travel}\!\left(
\operatorname{gauge}\!\left(H,
\operatorname{expandAt}(S.\mathrm{ratio.embed}(x),U)\right),
i.\mathrm{val}+\operatorname{centerRoot}(S.\mathrm{patch},y),
\operatorname{straight}(a,S.\mathrm{patch}.L.\mathrm{val})
\right)\,g(i)^{-1}.
\end{aligned}
\]
Its pointwise chord is bounded by
\[
G.\mathrm{chord}(f(i))+d(i)+G.\mathrm{chord}(g(i)),
\]
with these complete source functions. By (30),
\[
l^4\sum_iS.\mathrm{patch.weight}(i)
 G.\mathrm{chord}(\xi^{-1}\operatorname{S.connector}(U,t.1)
  (\operatorname{plank}(x,y),a)(i)\eta)
\leq
\sum_iG.\mathrm{chord}(f(i))
+\sum_i d(i)
+\sum_iG.\mathrm{chord}(g(i)).
\tag{34}
\]
The source `traverse` counts the translated starting points
injectively at each path step. All straight paths lie in the same
macro box, by `subline`. It gives
\[
\sum_i d(i)
\leq
l\,\operatorname{edges}
(\operatorname{box}(\operatorname{macroR}(S.\mathrm{patch})),
 \operatorname{gauge}(H,\operatorname{expandAt}(S.\mathrm{ratio.embed}(x),U)))
\leq
T l^2\operatorname{port}(S,x,U).
\tag{35}
\]
The two pads each contribute
\(K l^2\operatorname{port}(S,x,U)\). Multiplying (31) by \(l^2\)
and using (34)–(35) yields the exact source statement
\[
\boxed{
\begin{aligned}
&l^2G.\mathrm{chord}
\left(\xi^{-1}S.\mathrm{prediction}(U,t)(\operatorname{plank}(x,y),a)\eta\right)\\
&\quad\leq
2\max(1,S.\mathrm{kernel.predictor\_cut}^{-1})
(2K+T)\operatorname{port}(S,x,U).
\end{aligned}
}
\tag{36}
\]
Both actual endpoint frame tags and the actual predictor tag are
present in this calculation. [Complete connector calculation][cost]
· [Straight-path count][macro]

## 7. Four whole predictor links give the coarse plaquette cost

In `qdc G K j`, let \(C,D\) be its returned planting coefficients.
The source binds
\[
a=2\max(1,K.\mathrm{predictor\_cut}^{-1})(2C+D)
\]
and returns the plaquette coefficient
\[
4a=8\max(1,K.\mathrm{predictor\_cut}^{-1})(2C+D)>0.
\tag{37}
\]
All these choices precede the physical periods and the blocking
side in that theorem.

For the source \(Q=S.\mathrm{prediction}(U,t)\) and
\(l=S.\mathrm{patch}.L.\mathrm{val}\), `qdc` calls the actual
planting endpoint map `y : Cover → G.El`.
Each of the four complete links, transformed by this map, has chord
at most
\[
z=\frac{a}{l^2}\operatorname{port}(S,x,U).
\]
For \(i=p.\mathrm{val}.1\) and \(k=p.\mathrm{val}.2\), the
source factorization is
\[
\begin{aligned}
&y(0)^{-1}\operatorname{faceValue}(Q,(x,p))y(0)\\
&=
\bigl[y(0)^{-1}Q(x,i)y(\operatorname{step}(i))\bigr]\\
&\quad\cdot
\bigl[y(\operatorname{step}(i))^{-1}
Q(x+\operatorname{step}(i),k)
y(\operatorname{step}(i)+\operatorname{step}(k))\bigr]\\
&\quad\cdot
\bigl[y(\operatorname{step}(k))^{-1}
Q(x+\operatorname{step}(k),i)
y(\operatorname{step}(i)+\operatorname{step}(k))\bigr]^{-1}\\
&\quad\cdot
\bigl[y(0)^{-1}Q(x,k)y(\operatorname{step}(k))\bigr]^{-1}.
\end{aligned}
\tag{38}
\]
All four required displacements lie in \(\operatorname{box}(2)\).
Chord subadditivity and inversion invariance give \(z+z+z+z=4z\).

For the physical coarse field, `comp` adds the four actual wire
differences, whose source name is
\[
\begin{aligned}
\operatorname{fuel}(Q,V,x,p)
={}&\operatorname{wire}(Q,V,(x,p.\mathrm{val}.1))\\
&+\operatorname{wire}(Q,V,(x+\operatorname{step}(p.\mathrm{val}.1),p.\mathrm{val}.2))\\
&+\operatorname{wire}(Q,V,(x+\operatorname{step}(p.\mathrm{val}.2),p.\mathrm{val}.1))\\
&+\operatorname{wire}(Q,V,(x,p.\mathrm{val}.2)),
\end{aligned}
\]
with
\[
\operatorname{wire}(Q,V,b)=G.\mathrm{chord}(V(b)Q(b)^{-1}).
\]
Thus the two outputs of `qdc` are exactly
\[
\begin{aligned}
G.\mathrm{chord}(\operatorname{faceValue}(Q,(x,p)))
&\leq\frac{4a}{l^2}\operatorname{port}(S,x,U),\\
G.\mathrm{chord}(\operatorname{faceValue}(V,(x,p)))
&\leq
\operatorname{fuel}(Q,V,x,p)
+\frac{4a}{l^2}\operatorname{port}(S,x,U).
\end{aligned}
\tag{39}
\]
[Full group products and comparison][cost]



## 8. E02 compares the literal tree slice with the original replica

### 8.1 The actual root-to-root walk

The following are the local binders of `Work.E02.answer`.
The fine bond is \((x,a)\), the actual forest is \(F\), and
the source names the actual tag array `t : S.Choices`.
The condition \(\operatorname{SliceSet}(S,F,U)\) holds.
Each source hike goes from its starting point to its prescribed
block root and satisfies
\[
\begin{aligned}
\operatorname{stop}(x,F.\mathrm{hike}(x))
&=S.\mathrm{ratio.embed}(S.\mathrm{ratio.parent}(x)),\\
(F.\mathrm{hike}(x)).\mathrm{length}
&\leq F.\mathrm{height}(x)
\leq4S.\mathrm{patch}.L.\mathrm{val},\\
\operatorname{travel}(U,x,F.\mathrm{hike}(x))&=1.
\end{aligned}
\tag{40}
\]
The final identity uses exactly the given trunk values, including
the inverses read on negative steps. [Forest recursion][pines]
· [Slice transport proof][e02]

The source `root_walk` chooses the complete walk
\[
w=
\operatorname{reverse}(F.\mathrm{hike}(x))
\mathbin{++}
\bigl[\operatorname{posDir}(a)\bigr]
\mathbin{++}
F.\mathrm{hike}(x+\operatorname{step}(a)).
\tag{41}
\]
Consequently
\[
\begin{aligned}
w.\mathrm{length}&\leq8S.\mathrm{patch}.L.\mathrm{val}+1,\\
\operatorname{stop}
(S.\mathrm{ratio.embed}(S.\mathrm{ratio.parent}(x)),w)
&=
S.\mathrm{ratio.embed}
(S.\mathrm{ratio.parent}(x+\operatorname{step}(a))),\\
\operatorname{travel}
(U,S.\mathrm{ratio.embed}(S.\mathrm{ratio.parent}(x)),w)
&=U(x,a).
\end{aligned}
\tag{42}
\]
No shorter path or replacement tree is used. The physical walk can
cross a periodic seam. [Full walk construction][e02]

### 8.2 The same macro gauge pays this whole walk

Fix the source inputs \(G,L,j,K\) of `E02`.
Its applicability domain keeps
\[
S.\mathrm{kernel}=K,\qquad
S.\mathrm{patch}.L=L,\qquad S.\mathrm{patch}.J=j,
\]
and the actual
\(\operatorname{usable}(S,U,S.\mathrm{ratio.parent}(x),t)\)
receipt. The period conditions are recorded in (48).
Let \(C,D>0\) be the planting coefficients for \(G,K,j\).
The source binds
\[
\begin{aligned}
l&=L.\mathrm{val}>0,\\
\alpha&=2\max(1,K.\mathrm{predictor\_cut}^{-1})(2C+D),\\
u&=(8l+1)Dl,\\
v&=Cl^2+\alpha/l^2+Cl^2.
\end{aligned}
\tag{43}
\]
The returned E02 coefficient is exactly
\[
\boxed{
u+v=(8D+2C)l^2+Dl+
\frac{2\max(1,K.\mathrm{predictor\_cut}^{-1})(2C+D)}{l^2}>0.
}
\tag{44}
\]
It is selected before physical periods and the actual tree.
Here \(L\) is the fixed blocking side of E02; this coefficient is
allowed to depend on \(L\).

For the given fine bond, the source uses
\[
\begin{aligned}
g&=S.\mathrm{ratio},&
i&=g.\mathrm{parent}(x),&
B&=g.\mathrm{embed}(i),\\
r&=\operatorname{macroR}(S.\mathrm{patch}),&
s&=\operatorname{port}(S,i,U),&
z&=\operatorname{stop}(0,w).
\end{aligned}
\tag{45}
\]
Here \(B\) is the source root site in E02, not the radius
\(\operatorname{radiusB}\) used later.
The macro gauge \(H\) and endpoint map \(p\) are the ones from
`planting` at this actual anchor and tag. They satisfy (28)–(29).

Since \(S.\mathrm{patch}.J\geq4\) and
\(S.\mathrm{patch}.L.\mathrm{val}\geq3\),
\[
\begin{aligned}
r
&=(S.\mathrm{patch}.J+7)S.\mathrm{patch}.L.\mathrm{val}\\
&\geq11S.\mathrm{patch}.L.\mathrm{val}\\
&\geq8S.\mathrm{patch}.L.\mathrm{val}+1
\geq w.\mathrm{length}.
\end{aligned}
\tag{46}
\]
The source `walk_bound` inducts over the true walk, growing the
cover box by one at each step. It therefore places \(z\) inside
\(\operatorname{box}(r)\) and gives
\[
\begin{aligned}
&G.\mathrm{chord}(H(0)U(x,a)H(z)^{-1})\\
&=
G.\mathrm{chord}\!\left(
\operatorname{travel}
(\operatorname{gauge}(H,\operatorname{expandAt}(B,U)),0,w)\right)\\
&\leq
w.\mathrm{length}\,
\operatorname{edges}
(\operatorname{box}(r),
 \operatorname{gauge}(H,\operatorname{expandAt}(B,U)))\\
&\leq(8l+1)Dl\,s=u\,s.
\end{aligned}
\tag{47}
\]
The first equality uses (42) and the full transport-gauge identity.
It includes the actual endpoint \(H(z)\).
[Walk bound and macro substitution][e02]

### 8.3 The lifted endpoint, including a crossing seam

The E02 interface requires
\[
100\operatorname{macroR}(S.\mathrm{patch})\leq f.\mathrm{val},
\qquad 1<c.\mathrm{val}.
\tag{48}
\]
The first inequality makes the wrapping map injective on the entire
macro box with the source's centered-lift convention.
The exact transport of endpoints gives
\[
\operatorname{wrap}(f,z)+B
=
g.\mathrm{embed}(g.\mathrm{parent}(x+\operatorname{step}(a))).
\tag{49}
\]

If \(g.\mathrm{parent}(x+\operatorname{step}(a))=i\), both
\(z\) and \(0\) lie in the macro box and (49) gives identical wraps.
Thus \(z=0\), and conjugation invariance in (47) yields
\[
G.\mathrm{chord}(U(x,a))\leq u\,s.
\tag{50}
\]
The actual \(\operatorname{replica}(g,V)(x,a)\) is one in this case.

If the two parents differ, `parents_hop` gives their exact
relation
\[
g.\mathrm{parent}(x+\operatorname{step}(a))
=i+\operatorname{step}(a).
\]
The source then binds
\[
y=\operatorname{step}(a):\operatorname{Cover},
\qquad
Z=\operatorname{centerRoot}(S.\mathrm{patch},y).
\]
The point \(Z\) lies in the macro box by `shifted`.
Using the actual `offsets` identity in (49) gives
\[
\operatorname{wrap}(f,z)+B
=
\operatorname{wrap}(f,Z)+B.
\]
Macro-box injectivity gives the exact equality
\[
z=Z.
\tag{51}
\]
This argument also applies when the physical neighboring root crosses
the periodic seam. [Endpoint proof][e02] · [Centered crossing][crossing]

### 8.4 The predictor is compared in that very same gauge

The source frame at its center equals one on both branches.
Taking just the center term in each nonnegative pad sum (29)
therefore gives
\[
G.\mathrm{chord}(H(0)p(0))\leq Cl^2s,
\qquad
G.\mathrm{chord}(H(Z)p(y))\leq Cl^2s.
\tag{52}
\]
The actual link
\[
Q=S.\mathrm{prediction}(U,t)(i,a)
\]
is the source-local group element in this part of E02.
Applying (36) to the same two pads at \(0\) and \(y\) gives
\[
G.\mathrm{chord}(p(0)^{-1}Qp(y))
\leq\frac{\alpha}{l^2}s.
\tag{53}
\]
The complete three-factor identity is
\[
H(0)QH(Z)^{-1}
=
(H(0)p(0))
(p(0)^{-1}Qp(y))
(H(Z)p(y))^{-1}.
\tag{54}
\]
Its chord is bounded by
\[
\left(Cl^2+\frac{\alpha}{l^2}+Cl^2\right)s=v\,s.
\tag{55}
\]

Combining (47), (51), and (55) gives
\[
\begin{aligned}
&G.\mathrm{chord}(U(x,a)Q^{-1})\\
&=
G.\mathrm{chord}\left(
(H(0)U(x,a)H(z)^{-1})
(H(0)QH(z)^{-1})^{-1}
\right)\\
&\leq(u+v)s.
\end{aligned}
\tag{56}
\]
The source replica on this crossing bond is \(V(i,a)\), and
\[
U(x,a)V(i,a)^{-1}
=
(U(x,a)Q^{-1})(QV(i,a)^{-1}).
\]
The second factor has chord exactly
\(\operatorname{wire}(S.\mathrm{prediction}(U,t),V,(i,a))\),
by inversion invariance. Together with the internal case (50),
the complete E02 output is
\[
\boxed{
\begin{aligned}
&G.\mathrm{chord}
\left(U(x,a)\operatorname{replica}(S.\mathrm{ratio},V)(x,a)^{-1}\right)\\
&\leq
(u+v)\operatorname{port}(S,S.\mathrm{ratio.parent}(x),U)\\
&\quad+
\begin{cases}
0,&S.\mathrm{ratio.parent}(x)=
S.\mathrm{ratio.parent}(x+\operatorname{step}(a)),\\
\operatorname{wire}
(S.\mathrm{prediction}(U,t),V,(S.\mathrm{ratio.parent}(x),a)),
&\text{otherwise}.
\end{cases}
\end{aligned}
}
\tag{57}
\]
The actual forest, original field and original tag have been kept at
every step. [Entire E02 proof][e02]

## 9. An unhit anchor supplies small fine faces and small actual noise

Return to the E08 binders. Let `A : Stores S` be the original
store, let \(p\in A.\mathrm{outs}(x)\) be unhit, and use the
source local names
\[
Q=S.\mathrm{prediction}(U,k),\qquad
E=A.\mathrm{spend}(U,Q,V,x).
\]
The actual `spend` keeps precisely the listed fine plaquettes
with
\[
\operatorname{largeT}(G,x,S.\mathrm{patch}.L)
<
\operatorname{toll}(U,b),
\]
the listed noise bonds with
\[
\operatorname{largeT}(G,x,S.\mathrm{patch}.L)
<
\operatorname{wire}(Q,V,b),
\]
and no flags. Its `place` includes all required parent images of
the plaquette's touched sites and both endpoints of each noise bond.
[Store definitions][seeds]

The unhit condition is literally
\[
p.1\notin
\operatorname{halo}
\left(\left\lfloor\frac{4\operatorname{radiusB}(x)}5\right\rfloor,
 E.\mathrm{place}\right).
\tag{58}
\]
Every site within that radius of \(p.1\) is in
\(A.\mathrm{dome}(5\operatorname{radiusB}(x))\):
the original membership in `outs` supplies a place site within
\(2\operatorname{radiusB}(x)\), and the triangle inequality pays
the added radius. This is `out_near_dome`, with no injectivity
requirement on the physical halo. [Exact halo argument][e08]

For any nearby fine plaquette \(b\), there are two cases.

- If \(b\in A.\mathrm{costs}\) and its toll exceeded
  \(\operatorname{largeT}\), it would be in \(E.\mathrm{costs}\).
  Its parent root belongs to its touched-site image and hence to
  \(E.\mathrm{place}\), contradicting (58).
- If \(b\notin A.\mathrm{costs}\), the exact
  `Plot.consumes` condition gives its toll at most
  \(\operatorname{fiery}/2\).

The same argument for a nearby noise bond uses its actual base
point in \(\operatorname{pinPos}\), `Plot.drive`, and the
unlisted bound \(2W\operatorname{fiery}\).
Consequently `unhit_local` gives
\[
\begin{aligned}
\operatorname{separation}(p.1,S.\mathrm{ratio.parent}(b.1))
&\leq\left\lfloor\frac{4\operatorname{radiusB}(x)}5\right\rfloor\\
&\Longrightarrow
\operatorname{toll}(U,b)
\leq\operatorname{largeT}(G,x,S.\mathrm{patch}.L),\\
\operatorname{separation}(p.1,b.1)
&\leq\left\lfloor\frac{4\operatorname{radiusB}(x)}5\right\rfloor\\
&\Longrightarrow
\operatorname{wire}(S.\mathrm{prediction}(U,k),V,b)
\leq\operatorname{largeT}(G,x,S.\mathrm{patch}.L),
\end{aligned}
\tag{59}
\]
provided
\[
\operatorname{fiery}/2\leq\operatorname{largeT},
\qquad
2W\operatorname{fiery}\leq\operatorname{largeT}.
\tag{60}
\]
There is no integration or averaging in this deduction.
[Actual case split][e08]

## 10. The common E08 constants and the exact integer margins

### 10.1 The constants are chosen before the scale and period

The source obtains \(J>0\) from `qdc G P.bind P.j` and \(D>0\)
from E02 at fixed \(G,L,P.j,P.bind\). In this section \(P\) is
again the original `Teller G`; \(J\) is the qdc coefficient,
distinct from its integer \(P.j\). The source binds
\[
\begin{aligned}
M&=(P.j+3)L.\mathrm{val}+4L.\mathrm{val}
  =(P.j+7)L.\mathrm{val},\\
nP&=|\operatorname{PlaqAxes}|=6,\\
K&=(2M+1)^4nP=6(2M+1)^4,\\
F'&=4+\frac{J}{(L.\mathrm{val})^2}K
   =4+\frac{6J(2M+1)^4}{(L.\mathrm{val})^2},\\
H&=16\cdot3^5\,nP\,F'=23328F',\\
C&=H+(DK+1).
\end{aligned}
\tag{61}
\]
Thus the exact coefficient in (1), with the geometric multiplicity
evaluated, is
\[
\boxed{
C=
93313+
\left(\frac{139968J}{(L.\mathrm{val})^2}+6D\right)(2M+1)^4>0.
}
\tag{62}
\]
The \(K\) in (61) is the source's real macro face count, not the
kernel-choice binder used earlier. This source-local rebinding occurs
inside `stitches_of_shell`.
These constants may depend on the blocking side. No physical torus
volume occurs in them. [Actual constant choices][e08]

### 10.2 The eventual scale conditions

The source scales are
\[
\operatorname{radiusB}(x)=\left\lceil(\log x)^2\right\rceil,
\qquad
\operatorname{betaF}(G,x,L)=x+G.\mathrm{slopeConstant}\log L.\mathrm{val}.
\]
The exact `eventual_radiusB` proof takes
\(\log x\geq k+1\) for any prescribed \(k\in\mathbb N\), and uses
\(k\leq(\log x)^2\leq\operatorname{radiusB}(x)\).

In the source `eventual_fiery`, the local real variable is
\(s=\operatorname{betaF}(G,x,L)>0\), and the fixed exponent is
\(e=1/200\). `Vac.Numbers.cost` supplies
\[
\exp((\log\log s)^2)\leq s^{1/200}
\]
eventually. Since \(s\to\infty\), any prescribed real coefficient
also obeys \(C\leq s^{1/200}\) eventually. Therefore
\[
\begin{aligned}
C\,\operatorname{fiery}(G,x,L)
&=C\,s^{-1/2}\exp((\log\log s)^2)\\
&\leq s^{-1/2+1/200+1/200}\\
&=s^{-49/100}
=\operatorname{largeT}(G,x,L).
\end{aligned}
\tag{63}
\]
This is used with the two coefficients \(2W\) and \(1/2\).
The proof of `Vac.Numbers.cost` exponentiates its exact eventual
inequality
\[
(\log\log s)^2\leq\frac1{200}\log s.
\]
The elementary logarithmic limit supplying that eventual inequality
is stated in `Vac.Numbers.monitor`.
[Threshold bodies][e08] · [Logarithmic monitor and exponentiation][treasury]

The common scale tail in `stitches_of_shell` consequently imposes
\[
B=\operatorname{radiusB}(x)\geq20(M+L.\mathrm{val}+1)
\tag{64}
\]
and (60), before every physical period and field. The serving condition
adds \(100(1+B)\leq c.\mathrm{val}\).
The source then sets
\[
r=\left\lfloor\frac B2\right\rfloor,\qquad
a=\operatorname{largeT}(G,x,L)\geq0.
\tag{65}
\]

### 10.3 Integer cutoffs are retained

From (64), \(B\geq20\) and
\(M+L.\mathrm{val}\leq B/20-1\). The required source margins are
\[
\boxed{
\left\lfloor\frac{2B}5\right\rfloor+1\leq r,\qquad
r+M+L.\mathrm{val}\leq\left\lfloor\frac{4B}5\right\rfloor,\qquad
r+2\leq\left\lfloor\frac{4B}5\right\rfloor.
}
\tag{66}
\]
For the first inequality, multiplying by two gives
\[
2\left\lfloor\frac{2B}5\right\rfloor+2
\leq\frac{4B}5+2\leq B,
\]
and the left-hand half is an integer. For the other two,
\[
\begin{aligned}
5(r+M+L.\mathrm{val})
&\leq\frac{5B}{2}+\frac B4-5
=\frac{11B}{4}-5\leq4B,\\
5(r+2)&\leq\frac{5B}{2}+10\leq4B.
\end{aligned}
\]
The quantities divided by five are compared with integers, which gives
the displayed floors exactly.

The physical-period hypotheses also give
\[
2r\leq B<100(1+B)\leq c.\mathrm{val},
\tag{67}
\]
and, since \(f.\mathrm{val}=c.\mathrm{val}L.\mathrm{val}\) with
\(L.\mathrm{val}\geq1\),
\[
100M\leq5B\leq100(1+B)\leq c.\mathrm{val}\leq f.\mathrm{val}.
\tag{68}
\]
Thus the same common tail supplies the strict coarse injectivity
condition for (15) and the original fine macro condition (48).
[Integer arithmetic in the actual proof][e08]

## 11. From fine faces and actual noise to one coarse gauge

### 11.1 Every macro charge is paid

For \(y:\operatorname{Site}(c)\) with
\(\operatorname{separation}(p.1,y)\leq r\), each fine point in the
macro cover around \(S.\mathrm{ratio.embed}(y)\) lies within fine
separation \(M\) from that root after wrapping. The source
`Corona.foreshorten` gives, for any such point \(x'\),
\[
L.\mathrm{val}\,
\operatorname{separation}(y,S.\mathrm{ratio.parent}(x'))
\leq M+L.\mathrm{val}.
\]
Since \(L.\mathrm{val}\geq1\), the triangle inequality and (66)
give
\[
\operatorname{separation}(p.1,S.\mathrm{ratio.parent}(x'))
\leq r+M+L.\mathrm{val}
\leq\left\lfloor\frac{4B}5\right\rfloor.
\tag{69}
\]
Every rooted fine plaquette is therefore covered by (59).
The cover count (12), now at the macro radius, proves exactly
\[
\boxed{
\operatorname{port}(S,y,U)
\leq(2M+1)^4nP\,a=K\,a.
}
\tag{70}
\]
The macro count includes repeated physical copies if they occur;
the proof does not divide it by a physical multiplicity.
[Parent-distance comparison][spend] · [Full port estimate][e08]

For every \(z\in\operatorname{box}(2)\),
\[
\operatorname{separation}(y,\operatorname{plank}(y,z))\leq2.
\]
Equation (66) places these sites inside the unhit-local halo and hence
inside \(A.\mathrm{dome}(5B)\). The actual `Plot.list`
condition therefore supplies
\[
\operatorname{usable}(S,U,y,k).
\tag{71}
\]
This is why the qdc input is valid for the original frame tags.
[Usability step][e08] · [Exact positive-mass condition][seeds]

### 11.2 All four wire terms are included

Apply qdc at this same \(y\) and \(k\). The four actual wire roots
are \(y\), \(y+\operatorname{step}(j.\mathrm{val}.1)\),
\(y+\operatorname{step}(j.\mathrm{val}.2)\), and \(y\).
The source one-step separation bound and (66) keep them inside
the radius \(\lfloor4B/5\rfloor\). Each wire is at most \(a\).
Consequently
\[
\begin{aligned}
\operatorname{fuel}(S.\mathrm{prediction}(U,k),V,y,j)
&\leq a+a+a+a=4a,\\
\operatorname{toll}(V,(y,j))
&\leq4a+\frac{J}{(L.\mathrm{val})^2}Ka\\
&=F'a.
\end{aligned}
\tag{72}
\]
This holds for every plaquette rooted within separation \(r\)
of \(p.1\), with the complete physical field \(V\).
[Actual qdc substitution][e08]

### 11.3 The coarse gauge cost

Apply (15) with
\(d=\lfloor2B/5\rfloor\), radius \(r\), and \(q=F'a\).
Equations (66)–(67) satisfy its exact domain. The resulting physical
gauge \(z\) obeys
\[
\begin{aligned}
&G.\mathrm{chord}(\operatorname{gauge}(z,V)(b))\\
&\leq16(2r+1)^5nP\,F'a\\
&\leq16(3B)^5nP\,F'a\\
&=H B^5a
\end{aligned}
\tag{73}
\]
for every bond rooted within \(\lfloor2B/5\rfloor\).
Here \(r\leq B\) and \(B\geq1\) give \(2r+1\leq3B\).
The source calls the final right-hand side
\[
t0=HB^5a\geq0.
\tag{74}
\]
[Coarse gauge step][e08]

## 12. The same gauge controls the original fine field

The source now uses the original fine bond
\(b:\operatorname{Bond}(f)\) with parent root inside
\(\lfloor2B/5\rfloor\). Its local binders are
\[
R=\operatorname{replica}(S.\mathrm{ratio},V),\qquad
y=S.\mathrm{ratio.parent}(b.1),\qquad
g=z\circ S.\mathrm{ratio.parent}.
\]
The parent root lies within \(r\). Thus (70), (71), (68), the original
tree-slice condition and E02 are all available for the same \(U,k,F\).
The E02 coefficient in this section is the \(D\) from (61).
The exact internal-or-crossing indicator is at most \(a\), by (59).
Hence
\[
\begin{aligned}
G.\mathrm{chord}(U(b)R(b)^{-1})
&\leq D\operatorname{port}(S,y,U)
+\begin{cases}0,&\text{internal bond},\\
\operatorname{wire}(S.\mathrm{prediction}(U,k),V,(y,b.2)),
&\text{crossing bond}
\end{cases}\\
&\leq DKa+a=(DK+1)a.
\end{aligned}
\tag{75}
\]

The exact `copied` identity is
\[
\operatorname{gauge}
(z\circ S.\mathrm{ratio.parent},
 \operatorname{replica}(S.\mathrm{ratio},V))
=
\operatorname{replica}
(S.\mathrm{ratio},\operatorname{gauge}(z,V)).
\tag{76}
\]
On an internal bond its value is one; on a crossing bond its chord
is bounded by (73). Therefore
\[
G.\mathrm{chord}(\operatorname{gauge}(g,R)(b))\leq t0.
\tag{77}
\]
The simultaneous gauge action gives the exact whole-group identity
\[
\begin{aligned}
\operatorname{gauge}(g,U)(b)
={}&
\left[g(b.1)(U(b)R(b)^{-1})g(b.1)^{-1}\right]
\operatorname{gauge}(g,R)(b).
\end{aligned}
\tag{78}
\]
Conjugation invariance, (75), and (77) yield
\[
G.\mathrm{chord}(\operatorname{gauge}(g,U)(b))
\leq(DK+1)a+HB^5a.
\tag{79}
\]

Finally \(B\geq1\), so both \(1\leq B^{10}\) and
\(B^5\leq B^{10}\). All coefficients and \(a\) are nonnegative.
Thus the exact common payment is
\[
\begin{aligned}
(DK+1)a+HB^5a
&\leq(DK+1)B^{10}a+HB^{10}a\\
&=(H+DK+1)B^{10}a\\
&=CB^{10}a.
\end{aligned}
\tag{80}
\]
The coarse estimate (73) is bounded by the same expression.
This proves both complete-field estimates in (1), using the one
actual gauge at the given unhit anchor.
[Replica covariance][chart] · [Final E08 assembly][e08]

## 13. What is supplied here and what remains imported

The source-level chain reconstructed here is
\[
\begin{gathered}
\operatorname{Axial.existence}
\quad\text{and}\quad
\operatorname{Pressure.synchronized}
\ \Longrightarrow\
\operatorname{planting},\\
\operatorname{light},\ \operatorname{traverse},\ \operatorname{price\_query}
\ \Longrightarrow\
\operatorname{indicated}
\ \Longrightarrow\
\operatorname{qdc},\\
\operatorname{root\_walk},\ \operatorname{inj\_macro},\
\operatorname{pad\_root},\ \operatorname{indicated}
\ \Longrightarrow\
\operatorname{Work.E02.answer},\\
\operatorname{unhit\_local},\ \operatorname{port\_le},\
\operatorname{qdc},\ \operatorname{axial\_patch},\
\operatorname{Work.E02.answer}
\ \Longrightarrow\
\operatorname{Work.E08.stitches\_of\_shell}.
\end{gathered}
\]

| Point | Exact scope |
|---|---|
| Axial producer | Full slab recurrence, complete internal faces, factor \(16\), physical descent and strict period condition are expanded. |
| Actual frame | Both minimizing and fallback branches are retained; the minimizing branch uses the exact global `Pressure.cluster` contract. |
| Predictor | Actual tags, both native branches, the full \(L^{-4}\) selector count, and the resulting \(L^{-2}\) cost are expanded. |
| Fine link | The literal forest, actual hikes, complete macro walk and seam endpoint are retained. |
| E08 tail | The coefficient is fixed before the common scale tail and before every physical period and original field. Its dependence on blocking side is explicit. |
| Branch regularity | These chord estimates do not establish differentiability across branch changes or the separate predictor-derivative estimates. |
| Nonlinear analytic boundary | `Pressure.cluster` was read at its direct proof body and consumed through (20); `Gauge.nearest_approximate` and its analytic chart suppliers remain unexpanded here. |
| Global maximum and counts | The E04 maximum and the other E01 payment uses are not reproduced in this unit. |

The syntactic E08 interface is
\[
\mathrm{E01}\longrightarrow\mathrm{E02}\longrightarrow
\forall (G:\mathrm{Gauge})\,(P:\mathrm{Teller}(G))\,
(L:\mathrm{Side})\,(W:\mathbb R),\quad
0<W\Longrightarrow\mathrm{Stitches}(P,L,W).
\]
Its actual `Work.E08.answer` proof discards the first argument
and calls `stitches_of_shell` using only the E02 supplier.
This does not remove E01 from any other packet or energy consumer.
The present result fills the previously unexpanded E08 and E02
assembly at the stated nonlinear supplier boundary. It does not
certify the full transitive construction. [Actual final proof][e08]

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[energy]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Bid/Energy.lean
[seeds]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Seeds.lean
[e02]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E02.lean
[e08]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/E08.lean
[slide]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Slide.lean
[pick]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Pick.lean
[foliation]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Foliation.lean
[faces]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Faces.lean
[fill]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Corona/Fill.lean
[route]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Route.lean
[gauge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Gauge.lean
[center]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Center.lean
[single]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Single.lean
[synchronize]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Synchronize.lean
[nearest]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Nearest.lean
[macro]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Macro.lean
[cost]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Pressure/Cost.lean
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean
[pines]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Tree/Pines.lean
[crossing]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Crossing.lean
[chart]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PCalc/Chart.lean
[spend]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Corona/Spend.lean
[treasury]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Vac/Treasury.lean
