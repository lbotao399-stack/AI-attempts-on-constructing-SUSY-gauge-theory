# Repeated-polymer Mayer logarithm: the actual absolute bound and identity

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Date: 25 November 2026. Project input:
`682f6360f0271a86f725d44f710d76970e974520`.

Pinned source:
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
`submissions/openai-20261028/`; original submission
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

This unit reconstructs the producer of `Ursell.log_hit_tail`, then
the separate coefficient recurrence and actual real gas/log identity.
It finally substitutes the physical unforced alphabet and the
`Armada` derivative majorants. Repeated addresses retain all their
numbered occurrences and factorials.

All mathematical identifiers below are used in the cited source.
`SumBudget f C` means all three statements
\[
\forall i,\quad 0\le f(i),\qquad
\operatorname{Summable}(f),\qquad
\sum_i f(i)\le C.
\]
A bound on a totalized infinite sum alone is insufficient.
[Budget definition][activities] · [Budget producers][basic]

## 1. Exact target, occurrence type, and hypotheses

Here the source's `n : Side` is the finite periodic lattice side;
`ι` is the complete polymer-address type; `X i : Support n`
is its actual footprint; `B` is a natural cover radius.
`R : ι → ι → Prop` is the actual incompatibility relation.
For this section `w : ι → ℝ` is a nonnegative majorant.

The source's \(\operatorname{coverNumber}(B,Y)\) is the minimum
number of centers whose radius-\(B\) periodic balls cover \(Y\)
and whose complete union is connected by lattice steps of separation
at most one. The minimum concerns the complete union of balls, as
required by the source's `covers` definition. It is not a count made
after unwrapping the torus. [Native cover definition][support]

A tuple of \(m+1\) occurrences has the exact source type
\[
z:\operatorname{Tuple}(\iota,m)
  =\operatorname{Option}(\operatorname{Fin}(m))\longrightarrow\iota.
\]
The position \(\mathrm{none}\) is distinguished only for the proof.
There is no injectivity condition on \(z\). The full cluster index is
\[
\operatorname{Clusters}(\iota)
 =\sum_{m:\mathbb N}\operatorname{Tuple}(\iota,m).
\]
Thus `z.1` counts the nonroot positions, and every cluster has
\(\mathrm{z.1}+1\) occurrences. There is no zero-occurrence logarithm
term.

For a finite occurrence type, \(\operatorname{pot}(R,z)\) consists of
the two-element sets of positions such that \(R\) holds for both
ordered pairs of their labels. The source's connected coefficient is
exactly
\[
\operatorname{coefficient}(R,z)
 =
 \sum_{\substack{g\subseteq\operatorname{pot}(R,z)\\
                 \operatorname{reaches}(g)}}
 (-1)^{|g|}.
\]
Here \(\operatorname{reaches}(g)\) means that every pair of occurrence
positions is connected by a path of edges in \(g\). Distinct positions
with the same address can be adjacent when \(R(i,i)\) holds.

In the following source definitions, \(Y:\operatorname{Support}(n)\)
is any support and \(a\) is a real cover exponent. The complete
support and absolute coefficient are
\[
\begin{aligned}
\operatorname{unionOf}(X,z)
 &=\bigcup_{i:\operatorname{Option}(\operatorname{Fin}(m))}X(z(i)),\\
\operatorname{clusters}(R,w,z)
 &=
 \frac{|\operatorname{coefficient}(R,z)|}{(m+1)!}
 \prod_{i:\operatorname{Option}(\operatorname{Fin}(m))}w(z(i)),\\
\operatorname{currency}(B,a,Y)
 &=\exp\!\bigl(a\,\operatorname{coverNumber}(B,Y)\bigr),\\
\operatorname{charge}(X,B,w,a,i)
 &=w(i)\exp\!\bigl(a\,\operatorname{coverNumber}(B,X(i))\bigr).
\end{aligned}
\]
The source's cover number applies to the actual periodic support,
including winding supports. [Occurrence and graph definitions][ursell]
· [Cluster definitions][clusters] · [Cover weight][weigh]

The input \(\operatorname{Tests}(R,X)\) is precisely
\[
\forall i,j,\quad R(i,j)\Longrightarrow
 \operatorname{Ac.meets}(X,j,X(i)),
\]
where \(\operatorname{Ac.meets}(X,j,Y)\) means
\(X(j)\cap Y\ne\varnothing\). It only pays incompatibilities already in
\(R\).

The source's \(\operatorname{Ac.Hit}(X,B,w,a,\gamma)\) is the per-site
receipt
\[
\forall x:\operatorname{Site}(n),\quad
\operatorname{SumBudget}\left(
 i\longmapsto
 \begin{cases}
 w(i)e^{a\operatorname{coverNumber}(B,X(i))},&x\in X(i),\\
 0,&x\notin X(i),
 \end{cases}
 \ \gamma\right).
\]
For the real price, reserve, and tail parameters \(\gamma,\delta,q\),
its \(\operatorname{Ready}(X,B,w,a,\gamma,\delta,q)\) requires
\[
\begin{gathered}
\gamma>0,\qquad \delta>0,\qquad
\frac{4(B+B+1)^4\gamma}{\delta}\le q<1,\\
\forall i,\quad w(i)\ge0,\qquad
\operatorname{Ac.Hit}(X,B,w,a+\delta,\gamma).
\end{gathered}
\]
The positive left side also gives \(q>0\).
The factor \((B+B+1)^4\) is exactly
\(\operatorname{Animals.ballCost}(B)\). [Hit definition][actree]
· [Ready definition][forest] · [Exact lattice cardinal factor][animals]

Under these inputs and \(a\ge0\), the target `log_hit_tail` is
\[
\boxed{
\begin{aligned}
&\sum_{k=m}^{\infty}
 \sum_{z:\operatorname{Option}(\operatorname{Fin}(k))\to\iota}
 \mathbf1_{\{x\in\operatorname{unionOf}(X,z)\}}\,
 \frac{|\operatorname{coefficient}(R,z)|}{(k+1)!}\\
&\hspace{24mm}\cdot
 \left(\prod_{i:\operatorname{Option}(\operatorname{Fin}(k))}
           w(z(i))\right)
 e^{a\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))}
 \le \frac{\gamma q^m}{1-q}.
\end{aligned}}
\]
The theorem supplies nonnegativity and summability as well.
The cutoff \(m\) therefore retains clusters with at least \(m+1\)
occurrences. At \(m=0\) it includes all positive arities.

The `log_hit_tail` proof does not require `Hard R`.
For the later real gas identity, the additional `Hard R` input is
\[
\forall i,\ R(i,i),\qquad
\forall i,j,\ R(i,j)\Longrightarrow R(j,i).
\]
The physical choice is
\[
\operatorname{blocked}(X,i,j)
 \quad\Longleftrightarrow\quad
 i=j\ \lor\ X(i)\cap X(j)\ne\varnothing.
\]
For this relation, `Tests` requires nonempty footprints, as ensured
by the physical unforced address subtype. [Exact tail theorem][clusters]
· [Hard relation][gas]

## 2. Why repeated labels remain summable

### 2.1 The parent-map factorial is calculated

The source's parent map is
\[
p:\alpha\longrightarrow\operatorname{Option}(\alpha).
\]
\(\operatorname{Ranked}(p)\) means that some
\(h:\alpha\to\mathbb N\) satisfies
\[
p(i)=\mathrm{some}(j)\Longrightarrow h(j)<h(i).
\]
Following parents therefore terminates at \(\mathrm{none}\).
For a finite parent codomain \(\beta\), the source defines
\[
\begin{aligned}
\operatorname{children}(p,i)&=|\{j:p(j)=i\}|,\\
\operatorname{fanout}(p)&=\prod_{i:\beta}
                              \operatorname{children}(p,i)!.
\end{aligned}
\]

In the next calculation, `n,k` are the source's local natural
numbers in `Parent.total_fanout`, not the lattice side.
For \(p:\operatorname{Fin}(n)\to\beta\),
\[
\sum_{i:\beta}\operatorname{children}(p,i)=n.
\]
Adding one new child with parent \(i\) changes the factorial product by
\[
\operatorname{fanout}(\operatorname{Fin.cons}(i,p))
 =
 \bigl(\operatorname{children}(p,i)+1\bigr)
 \operatorname{fanout}(p).
\]
Consequently
\[
\begin{aligned}
\sum_{p:\operatorname{Fin}(n+1)\to\beta}\operatorname{fanout}(p)
&=
\sum_{p:\operatorname{Fin}(n)\to\beta}
 \sum_{i:\beta}
 \bigl(\operatorname{children}(p,i)+1\bigr)
 \operatorname{fanout}(p)\\
&=(n+|\beta|)
  \sum_{p:\operatorname{Fin}(n)\to\beta}\operatorname{fanout}(p).
\end{aligned}
\]
Starting at the empty domain, whose sum is one, gives, when
\(|\beta|=k+1\),
\[
\sum_{p:\operatorname{Fin}(n)\to\beta}\operatorname{fanout}(p)
 =\frac{(n+k)!}{k!}
 =\binom{n+k}{k}n!.
\]
In particular,
\[
\begin{aligned}
\sum_{p:\operatorname{Fin}(m)\to
            \operatorname{Option}(\operatorname{Fin}(m))}
     \operatorname{fanout}(p)
 &=\binom{2m}{m}m!\\
 &\le 2^{2m}m!
 =4^m m!.
\end{aligned}
\]
This sum deliberately includes all parent maps. The cyclic or otherwise
unranked maps later have zero forest weight. Every branching
factorial is included. [Full factorial proof][parent]

### 2.2 Products of substochastic rows

The next source theorem has finite position type \(\alpha\), finite
label type \(\beta\), an external support datum \(Y:\tau\),
\(X:\beta\to\tau\), and \(K:\tau\to\beta\to\mathbb R\), with
\[
\forall i:\tau,\ \forall j:\beta,\quad K(i,j)\ge0,
\qquad
\forall i:\tau,\quad\sum_{j:\beta}K(i,j)\le1.
\]
The source
\(\operatorname{label}(Y,f)\) evaluates to \(Y\) at \(\mathrm{none}\)
and to \(f(i)\) at \(\mathrm{some}(i)\).

For every ranked \(p\), `substochastic` proves
\[
\sum_{z:\alpha\to\beta}
 \prod_{i:\alpha}
 K\!\left(
     \operatorname{label}(Y,X\circ z,p(i)),z(i)
   \right)\le1.
\]

The proof sums a maximal-rank active position first. No other active
factor reads its label as a parent label: such a parent relation would
strictly increase the rank beyond the chosen maximum. Thus, fixing all
other labels, the remaining product is the source's nonnegative
\[
M=\prod_{j\ne i}u(j),
\]
and the active-label sum is exactly
\[
\sum_{a:\beta}K(\operatorname{value}(z(b),i),a)\,M
 \le M.
\]
The source replaces that one row by
\(P(a)=\mathbf1_{\{a=b\}}\), whose sum is one, and inducts on the
remaining active positions. It handles the empty position type and
empty label type separately. The sums always range over all
assignments, so equal labels at any positions remain present.
[Complete leaf-elimination proof][parent]

### 2.3 One cover reserve pays every child factorial

Return to the lattice-side notation of §1. The source defines
\[
\begin{aligned}
\operatorname{stretch}(B,\gamma,\delta)
 &=\frac{(B+B+1)^4\gamma}{\delta},\\
\operatorname{degreePrice}(B,\gamma,\delta)
 &=\frac{4(B+B+1)^4\gamma}{\delta},\\
\operatorname{fanPrice}(B,\delta,Y)
 &=\max\bigl(\delta\operatorname{coverNumber}(B,Y),1\bigr),\\
\operatorname{overlapWeight}(X,B,w,a,Y,i)
 &=
 \mathbf1_{\{X(i)\cap Y\ne\varnothing\}}\,
 w(i)e^{a\operatorname{coverNumber}(B,X(i))}.
\end{aligned}
\]

For each finite address set \(D\), `Ac.demand` gives
\[
\begin{aligned}
\sum_{i\in D}\operatorname{overlapWeight}
 (X,B,w,a+\delta,Y,i)
&\le
 \sum_{x\in Y}\sum_{i\in D}
 \mathbf1_{\{x\in X(i)\}}\,
 w(i)e^{(a+\delta)\operatorname{coverNumber}(B,X(i))}\\
&\le |Y|\gamma.
\end{aligned}
\]
The exact geometric estimate is
\[
|Y|\le (B+B+1)^4\operatorname{coverNumber}(B,Y).
\]
Indeed, a realizing cover of \(Y\) has
\(\operatorname{coverNumber}(B,Y)\) centers, and each periodic halo
has at most \((B+B+1)^4\) sites. The proof bounds the cardinality
of the image of the center/box pairs; it does not assume those images
are disjoint. [Overlap demand and connected cover][actree]
· [Periodic cover cardinality][fill]

The normalized source kernel is
\[
\operatorname{kernel}(X,B,w,a,\gamma,\delta,Y,i)
 =
 \frac{\operatorname{overlapWeight}(X,B,w,a+\delta,Y,i)}
      {\operatorname{stretch}(B,\gamma,\delta)
       \operatorname{fanPrice}(B,\delta,Y)}.
\]
Both denominator factors are positive, and
\[
\begin{aligned}
\sum_{i\in D}\operatorname{kernel}
 (X,B,w,a,\gamma,\delta,Y,i)
&\le
 \frac{(B+B+1)^4\operatorname{coverNumber}(B,Y)\gamma}
      {\operatorname{stretch}(B,\gamma,\delta)
       \operatorname{fanPrice}(B,\delta,Y)}\\
&=
 \frac{\delta\operatorname{coverNumber}(B,Y)}
      {\max(\delta\operatorname{coverNumber}(B,Y),1)}
 \le1.
\end{aligned}
\]

For every natural child count \(k\), the exponential series gives
\[
\operatorname{fanPrice}(B,\delta,Y)^k
 \le k!\,e^{\delta\operatorname{coverNumber}(B,Y)}.
\]
When \(\delta\operatorname{coverNumber}(B,Y)\ge1\), this follows
from its \(k\)-th exponential term. When the quantity is at most one,
the left side is one and \(k!e^{\delta\operatorname{coverNumber}(B,Y)}
\ge1\). This also covers the empty support.

The installed parent support is the source's
\[
\operatorname{installed}(X,Y,z)
 =\operatorname{label}(Y,X\circ z).
\]
Grouping child factors by their parent and applying the preceding
inequality gives the full product estimate
\[
\begin{aligned}
&\prod_{i:\alpha}\operatorname{fanPrice}
 \bigl(B,\delta,\operatorname{installed}(X,Y,z,p(i))\bigr)\\
&\quad=
 \prod_{j:\operatorname{Option}(\alpha)}
 \operatorname{fanPrice}
 \bigl(B,\delta,\operatorname{installed}(X,Y,z,j)\bigr)^{
                      \operatorname{children}(p,j)}\\
&\quad\le
 \operatorname{fanout}(p)
 e^{\delta\operatorname{coverNumber}(B,Y)}
 \prod_{i:\alpha}
       e^{\delta\operatorname{coverNumber}(B,X(z(i)))}.
\end{aligned}
\]
[Kernel and child-factorial calculations][weigh]

### 2.4 Cancellation of the extra exponent and the global factorial

At each child position the kernel definition gives the exact identity
\[
\begin{aligned}
&\operatorname{overlapWeight}
 \bigl(X,B,w,a,\operatorname{installed}(X,Y,z,p(i)),z(i)\bigr)
 e^{\delta\operatorname{coverNumber}(B,X(z(i)))}\\
&\quad=
 \operatorname{stretch}(B,\gamma,\delta)\,
 \operatorname{fanPrice}
 \bigl(B,\delta,\operatorname{installed}(X,Y,z,p(i))\bigr)\\
&\hspace{30mm}\cdot
 \operatorname{kernel}
 \bigl(X,B,w,a,\gamma,\delta,
       \operatorname{installed}(X,Y,z,p(i)),z(i)\bigr).
\end{aligned}
\]
Multiplying over all positions, using §2.3, and cancelling the strictly
positive product of extra exponential weights yields `buy`:
\[
\begin{aligned}
&\prod_{i:\alpha}\operatorname{overlapWeight}
 \bigl(X,B,w,a,\operatorname{installed}(X,Y,z,p(i)),z(i)\bigr)\\
&\quad\le
 e^{\delta\operatorname{coverNumber}(B,Y)}
 \operatorname{stretch}(B,\gamma,\delta)^{|\alpha|}
 \operatorname{fanout}(p)\\
&\hspace{30mm}\cdot
 \prod_{i:\alpha}\operatorname{kernel}
 \bigl(X,B,w,a,\gamma,\delta,
       \operatorname{installed}(X,Y,z,p(i)),z(i)\bigr).
\end{aligned}
\]

The source's \(\operatorname{Sprouts}(X,Y,p,z)\) requires a ranked
parent map and an overlap at every parent-child edge. Its numbered
forest weight is
\[
\operatorname{forestWeight}(X,B,w,a,Y,p,z)
 =
 \begin{cases}
 \displaystyle
 \frac{\prod_{i:\alpha}
       w(z(i))e^{a\operatorname{coverNumber}(B,X(z(i)))}}{|\alpha|!},
   &\operatorname{Sprouts}(X,Y,p,z),\\
 0,&\text{otherwise}.
 \end{cases}
\]
For ranked \(p\), this is exactly the product of the overlap weights
divided by \(|\alpha|!\), including configurations where an edge fails
and both sides vanish.

Apply §2.2 to the restricted finite alphabet \(D\), with every
\(D\)-valued assignment included into \(\iota\) by its subtype value.
For \(\alpha=\operatorname{Fin}(m)\),
\[
\begin{aligned}
&\sum_{p:\operatorname{Fin}(m)\to\operatorname{Option}(\operatorname{Fin}(m))}
 \sum_{z:\operatorname{Fin}(m)\to D}
 \operatorname{forestWeight}(X,B,w,a,Y,p,z)\\
&\quad\le
 \frac{e^{\delta\operatorname{coverNumber}(B,Y)}
       \operatorname{stretch}(B,\gamma,\delta)^m}{m!}
 \sum_p\operatorname{fanout}(p)\\
&\quad\le
 \frac{e^{\delta\operatorname{coverNumber}(B,Y)}
       \operatorname{stretch}(B,\gamma,\delta)^m
       4^m m!}{m!}\\
&\quad=
 e^{\delta\operatorname{coverNumber}(B,Y)}
 \left(\frac{4(B+B+1)^4\gamma}{\delta}\right)^m\\
&\quad\le e^{\delta\operatorname{coverNumber}(B,Y)}q^m.
\end{aligned}
\]
The finite-set estimate is independent of \(D\).
`budget_assignments` places every finite population of labeled
forests inside one finite set containing all its labels. Hence the
same estimate supplies a `SumBudget` over an arbitrary address type
\(\iota\), including all repeated assignments. It does not replace
assignments by subsets of addresses.
[Full finite forest sum][weigh] · [Arbitrary-alphabet passage][array]
· [Forest budget][forest]

For a nonnegative root weight \(u\), assume the source's separate root
receipt
\[
\sum_{i:\iota}u(i)e^{(a+\delta)\operatorname{coverNumber}(B,X(i))}
 \le b
\]
together with its nonnegativity and summability.
`root_at` multiplies the forest budget rooted at \(X(i)\) by
\(u(i)e^{a\operatorname{coverNumber}(B,X(i))}\), then sums \(i\):
\[
\begin{aligned}
&\sum_{\substack{i:\iota\\
 p:\operatorname{Fin}(m)\to\operatorname{Option}(\operatorname{Fin}(m))\\
 z:\operatorname{Fin}(m)\to\iota}}
 u(i)e^{a\operatorname{coverNumber}(B,X(i))}
 \operatorname{forestWeight}(X,B,w,a,X(i),p,z)\\
&\quad\le
 q^m\sum_{i:\iota}
 u(i)e^{(a+\delta)\operatorname{coverNumber}(B,X(i))}
 \le bq^m.
\end{aligned}
\]
[Root budget][forest]


## 3. The alternating graph sum is bounded before taking absolute values

### 3.1 Canonical rooted graph data

For this section the source's occurrence positions are
\(V=\operatorname{Option}(\alpha)\), with \(\alpha\) finite.
The source `Breadth.Built` chooses a parent map \(p\), a depth
\(d:V\to\mathbb N\), and an injective numerical ordering \(f:V\to\mathbb N\),
such that
\[
\begin{gathered}
d(\mathrm{none})=0,\qquad
d(\mathrm{some}(i))=d(p(i))+1,\\
\operatorname{link}(g,p(i),\mathrm{some}(i)),\\
\operatorname{link}(g,i,j)\Longrightarrow d(j)\le d(i)+1,\\
\operatorname{link}(g,j,\mathrm{some}(i)),\
d(j)+1=d(\mathrm{some}(i))
 \Longrightarrow f(p(i))\le f(j).
\end{gathered}
\]
Thus the depth is the shortest-path depth from the root, and each parent
is the least-ordered predecessor at the preceding depth.
`Breadth.build` constructs the depth by the least natural path
length and chooses that least predecessor from the finite set.

The uniqueness arguments are substantive:

- For fixed \(p\), induction on depth proves
  \(\operatorname{Growth}(p,d)\) and
  \(\operatorname{Growth}(p,t)\) imply \(t=d\).
- For two `Built` receipts on the same graph, following paths
  gives both inequalities between their depths. Their parent
  candidates then satisfy both numerical ordering inequalities.
  Injectivity of \(f\) identifies the parents.

These are `unique_growth` and `unique`.
[Actual breadth-first construction and uniqueness][breadth]

### 3.2 Each fiber is a full interval of edge sets

Let \(T\) be the allowed occurrence-edge set. The compulsory parent
edges are the source's
\[
\operatorname{stem}(p)
 =\bigl\{\{p(i),\mathrm{some}(i)\}:i:\alpha\bigr\}.
\]
The source \(\operatorname{token}(T,p,d,f)\) keeps precisely the edges
\(e\in T\) satisfying
\[
\begin{aligned}
&\forall i,j,\quad
 \operatorname{link}(\{e\},i,j)\Longrightarrow d(j)\le d(i)+1,\\
&\forall i,j,\quad
 \operatorname{link}(\{e\},j,\mathrm{some}(i)),\
 d(j)+1=d(\mathrm{some}(i))
 \Longrightarrow f(p(i))\le f(j).
\end{aligned}
\]
For a parent map with a nonempty fiber, choose its source depth from
one graph in that fiber. The two implications `allowed_range` and
`ranges_allowed`, followed by the uniqueness just established, prove
that all connected graphs with this chosen parent map are exactly
\[
\operatorname{stem}(p)\subseteq g
 \subseteq\operatorname{token}(T,p,d,f).
\]
The depth \(d\) is fixed throughout this fiber. An empty fiber
contributes zero and requires no such depth choice.

For the source's finite edge sets \(L\subseteq U\), the alternating
interval sum is
\[
\sum_{L\subseteq g\subseteq U}(-1)^{|g|}
 =
 \begin{cases}
 (-1)^{|L|},&L=U,\\
 0,&L\ne U.
 \end{cases}
\]
For the second case, choose one edge in \(U\setminus L\). Inserting or
erasing that edge is a fixed-point-free involution of the interval and
reverses the sign. This is the full proof of `Graph.interval`.

Partition the connected subgraphs by their canonical parent map,
perform this cancellation inside each fiber, and only then apply the
triangle inequality:
\[
\begin{aligned}
|\operatorname{mass}(T)|
&=
 \left|
 \sum_p
 \sum_{\substack{g\subseteq T,\ \operatorname{reaches}(g)\\
                 \operatorname{seed}(g)=p}}
 (-1)^{|g|}
 \right|\\
&\le
 \sum_p
 \left|
 \sum_{\substack{g\subseteq T,\ \operatorname{reaches}(g)\\
                 \operatorname{seed}(g)=p}}
 (-1)^{|g|}
 \right|\\
&\le
 \sum_p
 \mathbf1_{\{\operatorname{sprouts}(T,p)\}}.
\end{aligned}
\]
Here \(\operatorname{sprouts}(T,p)\) means a ranked parent map whose
parent-child edges all belong to \(T\). This is `Graph.pay`.
It estimates the absolute value of the actual alternating sum,
retaining its cancellations. [Full interval proof and graph bound][graph]

## 4. Marking an arbitrary occurrence and restoring \((m+1)!\)

The source's root-marked weight, for nonnegative \(u,w\), is
\[
\operatorname{atVertex}(R,w,u,j,z)
 =
 \frac{|\operatorname{coefficient}(R,z)|}{m!}
 \prod_{i:\operatorname{Option}(\operatorname{Fin}(m))}
 \begin{cases}
 u(z(i)),&i=j,\\
 w(z(i)),&i\ne j.
 \end{cases}
\]
Its denominator is \(m!\), since the marked root is already designated.

For \(j=\mathrm{none}\), `Graph.pay` and `Tests R X` give the
rooted forest comparison. The exact reindexing is the source's
\[
\operatorname{indexRoot}(z,p)
 =\bigl(z(\mathrm{none}),p,z\circ\mathrm{some}\bigr).
\]
This map from the pair \((z,p)\) is injective: its three entries recover
the root label, the parent map, and every other occurrence label.
No repeated address is lost.

Using the root receipt of §2.4 gives
\[
\begin{aligned}
&\operatorname{SumBudget}\Bigl(
 z\longmapsto
 \operatorname{atVertex}\bigl(
 R,\operatorname{charge}(X,B,w,a),
   \operatorname{charge}(X,B,u,a),\mathrm{none},z\bigr),
 \ bq^m\Bigr).
\end{aligned}
\]
For an arbitrary position \(j\), swap \(j\) and \(\mathrm{none}\).
The source's `Ursell.relabel` proves equality of the full connected
coefficient under this permutation, and the finite product is carried
with it. The same budget therefore holds for every \(j\).
[Root comparison, injectivity, and arbitrary-root proof][clusters]
· [Exact coefficient permutation][ursell]

Now let the source's \(Q:\iota\to\mathrm{Prop}\) be the property to be
marked, and
\[
\operatorname{marked}(Q,w,i)
 =
 \begin{cases}w(i),&Q(i),\\0,&\text{otherwise}.\end{cases}
\]
Assume the corresponding root budget
\[
\operatorname{SumBudget}\bigl(
 \operatorname{charge}(X,B,\operatorname{marked}(Q,w),a+\delta),
 \ b\bigr).
\]
For a tuple with \(Q(z(j))\), its root product at \(j\) is the full
unmarked product. The factorial identity gives
\[
\begin{aligned}
&\operatorname{clusters}
 \bigl(R,\operatorname{charge}(X,B,w,a),z\bigr)\\
&\quad=
 \frac{1}{m+1}\operatorname{atVertex}\bigl(
 R,\operatorname{charge}(X,B,w,a),
   \operatorname{charge}(X,B,\operatorname{marked}(Q,w),a),j,z
 \bigr),
\end{aligned}
\]
because \((m+1)!=(m+1)m!\).

All other root contributions are nonnegative, so
\[
\begin{aligned}
&\mathbf1_{\{\exists j,\ Q(z(j))\}}
 \operatorname{clusters}
   \bigl(R,\operatorname{charge}(X,B,w,a),z\bigr)\\
&\quad\le
 \frac{1}{m+1}
 \sum_{j:\operatorname{Option}(\operatorname{Fin}(m))}
 \operatorname{atVertex}\bigl(
 R,\operatorname{charge}(X,B,w,a),
   \operatorname{charge}(X,B,\operatorname{marked}(Q,w),a),j,z
 \bigr).
\end{aligned}
\]
Summing the \(m+1\) root budgets therefore yields exactly
\[
\frac{1}{m+1}\sum_{j:\operatorname{Option}(\operatorname{Fin}(m))}
 bq^m=bq^m.
\]
This is `cluster_at`. It permits any number of occurrences satisfying
\(Q\); their repeated contribution is controlled by the displayed
inequality and the precise average. [Marked cluster proof][clusters]

Summing over every degree \(k\ge m\), `cluster_tail` gives
\[
\begin{aligned}
&\sum_{k=m}^{\infty}
 \sum_{z:\operatorname{Option}(\operatorname{Fin}(k))\to\iota}
 \mathbf1_{\{\exists j,\ Q(z(j))\}}
 \operatorname{clusters}
   \bigl(R,\operatorname{charge}(X,B,w,a),z\bigr)\\
&\quad\le\sum_{k=m}^{\infty}bq^k
 =bq^m\sum_{k=0}^{\infty}q^k
 =\frac{bq^m}{1-q}.
\end{aligned}
\]
The source's sigma/fiber budget lemmas establish the summability
needed for these sums; \(0<q<1\) was proved from `Ready`.
[Degree-tail producer][basic] · [Sigma budgets][array]
· [Cluster tail][clusters]

## 5. The actual union support and the site-hit tail

Suppose first \(\operatorname{coefficient}(R,z)\ne0\).
Its finite defining sum then has at least one connected subgraph.
A rooted parent map in that graph, supplied by `Breadth.build`,
becomes a support-overlap parent map through `Tests R X`.

`Forest.rooted_paths` constructs an overlap path from the root
support to every occurrence support. `Ac.cover` joins the supports
along those paths, yielding
\[
\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))
 \le
 \sum_{i:\operatorname{Option}(\operatorname{Fin}(m))}
       \operatorname{coverNumber}(B,X(z(i))).
\]
The proof of `Ac.cover` adds a support touching the already joined
union and uses the source's intersecting-support cover inequality.
It does not need pairwise disjoint supports or distinct labels.

Since \(a\ge0\),
\[
\begin{aligned}
&e^{a\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))}\\
&\quad\le
 \prod_{i:\operatorname{Option}(\operatorname{Fin}(m))}
 e^{a\operatorname{coverNumber}(B,X(z(i)))}.
\end{aligned}
\]
Multiplying by the nonnegative coefficient and weight product gives
\[
\begin{aligned}
&\operatorname{clusters}(R,w,z)
 e^{a\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))}\\
&\quad\le
 \operatorname{clusters}\bigl(
 R,\operatorname{charge}(X,B,w,a),z\bigr).
\end{aligned}
\]
If the coefficient vanishes, both sides vanish. These are
`connected_pay` and `pay_cover`. [Connected support payment][forest]
· [Actual coefficient support payment][clusters] · [Cover union proof][actree]

For the site \(x\), choose the source's property \(Q(i)\) to be
\(x\in X(i)\). The `Ready` hit receipt is exactly
\[
\operatorname{SumBudget}\bigl(
 \operatorname{charge}(X,B,\operatorname{marked}(Q,w),a+\delta),
 \ \gamma\bigr).
\]
Also
\[
x\in\operatorname{unionOf}(X,z)
 \quad\Longleftrightarrow\quad
 \exists j,\ x\in X(z(j)).
\]
Substitute \(b=\gamma\) in §4 and then apply the actual-union payment.
The result is precisely the boxed `log_hit_tail` in §1, with
\[
\frac{\gamma q^m}{1-q}
\]
and no lattice-volume factor.

At \(m=0\), the source's `Price.logWeighed` reads this as
\[
\operatorname{Ac.Hit}\!\left(
  [z\mapsto\operatorname{unionOf}(X,z.2)],
  B,
  \bigl[z\longmapsto\operatorname{clusters}(\operatorname{blocked}(X),w,z.2)\bigr],
  a,\frac{\gamma}{1-q}\right).
\]
This is the per-site absolute budget for the complete logarithm
alphabet. [Tail conclusion][clusters] · [Actual log-price consumer][prices]

## 6. The coefficient recurrence is an exact graph decomposition

For this section the source's address type \(\iota\) is finite.
The amplitudes \(w:\iota\to\mathbb R\) may have either sign.
For a finite occurrence type \(\alpha\), define the source quantities
\[
\begin{aligned}
\operatorname{allMass}(T)
 &=\sum_{g\subseteq T}(-1)^{|g|},\\
\operatorname{all}(R,w,\alpha)
 &=\sum_{z:\alpha\to\iota}
    \operatorname{allMass}(\operatorname{pot}(R,z))
    \prod_{i:\alpha}w(z(i)),\\
\operatorname{linked}(R,w,\alpha)
 &=\sum_{z:\alpha\to\iota}
    \operatorname{coefficient}(R,z)
    \prod_{i:\alpha}w(z(i)),\\
\operatorname{gasRow}(R,w,m)
 &=\frac{\operatorname{all}(R,w,\operatorname{Fin}(m))}{m!},\\
\operatorname{logRow}(R,w,m)
 &=\frac{\operatorname{linked}
       (R,w,\operatorname{Option}(\operatorname{Fin}(m)))}{(m+1)!}.
\end{aligned}
\]
The finite product identity gives
\[
\operatorname{allMass}(T)
 =\prod_{e\in T}(1-1)
 =
 \begin{cases}1,&T=\varnothing,\\0,&T\ne\varnothing.\end{cases}
\]

Choose the source's occurrence position \(o:\alpha\). Every graph
\(g\subseteq\operatorname{pot}(R,z)\) has a unique actual connected
component \(\operatorname{island}(o,g)\) containing \(o\). Restrict the
graph to that component and to its complement. No edge crosses between
them; the two edge sets are disjoint and reconstruct \(g\) exactly.
Their signs multiply:
\[
(-1)^{|g|}
 =
 (-1)^{|\operatorname{part}(\operatorname{island}(o,g),g)|}
 (-1)^{|\operatorname{part}(\operatorname{island}(o,g)^c,g)|}.
\]
The source's `main_to`, `main_back`, `main_inj`, and
`split_price` verify this bijection and its weight. Consequently
\[
\begin{aligned}
\operatorname{allMass}(\operatorname{pot}(R,z))
&=
 \sum_{\substack{s\subseteq\alpha\\o\in s}}
 \operatorname{coefficient}
   (R,\operatorname{restrict}(s,z))\\
&\hspace{18mm}\cdot
 \operatorname{allMass}\!\left(
 \operatorname{pot}(R,\operatorname{restrict}(s^c,z))\right).
\end{aligned}
\]
\(\operatorname{restrict}(s,z)\) retains the complete labels at the
positions belonging to \(s\). Equal addresses at distinct positions
remain distinct positions in this decomposition.
[Graph-component bijection and partition identity][partition]

For each \(s\), assignments to \(s\) and \(s^c\) are independent.
The source's explicit `parts` equivalence splits the assignment,
and the full weight product factors over those two position sets.
For \(\alpha=\operatorname{Option}(\operatorname{Fin}(m))\) and
\(o=\mathrm{none}\), there are exactly \(\binom{m}{k}\) subsets
containing the root and \(k\) of the other positions. Thus
\[
\begin{aligned}
&\operatorname{all}
 (R,w,\operatorname{Option}(\operatorname{Fin}(m)))\\
&\quad=
 \sum_{k=0}^{m}\binom{m}{k}
 \operatorname{linked}
 (R,w,\operatorname{Option}(\operatorname{Fin}(k)))
 \operatorname{all}(R,w,\operatorname{Fin}(m-k)).
\end{aligned}
\]

Using \(\binom{m}{k}k!(m-k)!=m!\) gives the full factorial calculation
\[
\begin{aligned}
(m+1)\operatorname{gasRow}(R,w,m+1)
&=
 \frac{\operatorname{all}
  (R,w,\operatorname{Option}(\operatorname{Fin}(m)))}{m!}\\
&=
 \sum_{k=0}^{m}
 \frac{\operatorname{linked}
  (R,w,\operatorname{Option}(\operatorname{Fin}(k)))}{k!}
 \frac{\operatorname{all}(R,w,\operatorname{Fin}(m-k))}{(m-k)!}\\
&=
 \sum_{k=0}^{m}
 (k+1)\operatorname{logRow}(R,w,k)
       \operatorname{gasRow}(R,w,m-k).
\end{aligned}
\]
This is the literal `Coef.recurrence`, independently of the absolute
tree estimate. [All assignment sums and factorial recurrence][coef]

## 7. The actual finite gas and its real logarithm

### 7.1 Why the gas has the finite-set normalization

Under \(\operatorname{Hard}(R)\), the source defines
\[
\begin{aligned}
\operatorname{separated}(R,s)
 &\Longleftrightarrow
 \forall i,j\in s,\quad i\ne j\Longrightarrow\neg R(i,j),\\
\operatorname{value}(R,w,s)
 &=
 \begin{cases}
 \prod_{i\in s}w(i),&\operatorname{separated}(R,s),\\
 0,&\text{otherwise}.
 \end{cases}
\end{aligned}
\]
The condition \(\operatorname{pot}(R,z)=\varnothing\) is equivalent to
absence of incompatibility between distinct occurrence positions.
Such an assignment is injective: if two positions shared label \(i\),
the diagonal condition \(R(i,i)\) would violate this absence.

For every separated address set of cardinality \(m\), there are
exactly \(m!\) enumerations by \(\operatorname{Fin}(m)\). Therefore
\[
\begin{aligned}
\operatorname{gasRow}(R,w,m)
&=\frac1{m!}
  \sum_{\substack{s:\operatorname{Finset}(\iota)\\|s|=m}}
  m!\operatorname{value}(R,w,s)\\
&=
  \sum_{\substack{s:\operatorname{Finset}(\iota)\\|s|=m}}
       \operatorname{value}(R,w,s).
\end{aligned}
\]
In particular,
\[
\operatorname{gasRow}(R,w,0)=1,\qquad
m>|\iota|\Longrightarrow\operatorname{gasRow}(R,w,m)=0.
\]
Repeated occurrences are still present in
\(\operatorname{logRow}\); the connected coefficient has not imposed
injectivity there. [Actual gas enumeration][gas]

### 7.2 Absolute bounds justify the differentiated series

The source's signed logarithm term and total are
\[
\begin{aligned}
\operatorname{term}(R,w,z)
 &=\frac{\operatorname{coefficient}(R,z.2)}{(z.1+1)!}
     \prod_{i:\operatorname{Option}(\operatorname{Fin}(z.1))}
          w(z.2(i)),\\
\operatorname{logSum}(R,w)
 &=\sum_{z:\operatorname{Clusters}(\iota)}
          \operatorname{term}(R,w,z),\\
\operatorname{total}(R,w)
 &=\sum_{s:\operatorname{Finset}(\iota)}
          \operatorname{value}(R,w,s).
\end{aligned}
\]
Exactly,
\[
|\operatorname{term}(R,w,z)|
 =\operatorname{clusters}(R,[i\mapsto|w(i)|],z.2).
\]

Suppose the nonempty support family satisfies `Tests`, \(a\ge0\),
and \(\operatorname{Ready}(X,B,[i\mapsto|w(i)|],a,\gamma,\delta,q)\).
Summing the site-hit bounds over all \(n.\mathrm{val}^4\) sites pays
every nonzero address at least once. The source
`Product.everyone_ne` gives
\[
\operatorname{SumBudget}\!\left(
 i\longmapsto |w(i)|e^{(a+\delta)\operatorname{coverNumber}(B,X(i))},
 \ n.\mathrm{val}^4\gamma\right).
\]
Use \(Q(i)=\mathrm{True}\) in §4 and discard only exponential factors
which are at least one. Then
\[
\begin{aligned}
\sum_{z:\operatorname{Tuple}(\iota,m)}
 |\operatorname{term}(R,w,\langle m,z\rangle)|
 &\le n.\mathrm{val}^4\gamma q^m,\\
\sum_{z:\operatorname{Clusters}(\iota)}
 |\operatorname{term}(R,w,z)|
 &\le \frac{n.\mathrm{val}^4\gamma}{1-q}.
\end{aligned}
\]
Both inequalities are `SumBudget` statements. The first implies
\[
|\operatorname{logRow}(R,w,m)|
 \le n.\mathrm{val}^4\gamma q^m.
\]
The unrooted bound includes this explicit volume factor.
[Every-site budget][product] · [Absolute logarithm series][finitelog]

For the differential-equation proof, the source's local \(C\ge0\)
denotes a constant satisfying
\[
|\operatorname{logRow}(R,w,m)|\le Cq^m,\qquad 0<q<1.
\]
The application just proved uses \(C=n.\mathrm{val}^4\gamma\).

The source sets
\[
u=\frac{1+q^{-1}}2,\qquad L=(-u,u).
\]
Then
\[
u-1=\frac{1-q}{2q}>0,\qquad
qu=\frac{q+1}{2}<1,
\]
so both \(0\) and \(1\) lie in this interval.

In the following actual source functions, \(n\) is the natural
series degree; the earlier lattice side now enters through \(C\).
\[
\begin{aligned}
F(n,t)&=\operatorname{logRow}(R,w,n)t^{n+1},\\
D(n,t)&=(n+1)\operatorname{logRow}(R,w,n)t^n,\\
\operatorname{log}(t)&=\sum_{n=0}^{\infty}F(n,t),\\
\operatorname{slope}(t)&=\sum_{n=0}^{\infty}D(n,t),\\
W(n)&=C(n+1)(qu)^n.
\end{aligned}
\]
Here the source's function \(\operatorname{log}(t)\) is this power
series; \(\operatorname{Real.log}\) has not yet been applied to the gas.
For every \(t\in L\),
\[
\begin{aligned}
|D(n,t)|
&\le (n+1)Cq^n u^n\\
&=C(n+1)(qu)^n=W(n).
\end{aligned}
\]
The geometric-polynomial series \(\sum_nW(n)\) is summable because
\(0\le qu<1\). Every \(F(n,0)=0\). The source's termwise
differentiation theorem therefore gives
\[
\operatorname{log}'(t)=\operatorname{slope}(t)
\quad(t\in L).
\]
[Exact interval and differentiated-series proof][finitelog]

### 7.3 The recurrence proves positivity, then the logarithm identity

Let the source's \(s=|\iota|\), and
\[
\begin{aligned}
v(n,t)&=\operatorname{gasRow}(R,w,n)t^n,\\
P(t)&=\sum_{n=0}^{s}v(n,t),\\
d(n,t)&=(n+1)\operatorname{gasRow}(R,w,n+1)t^n.
\end{aligned}
\]
The finite polynomial satisfies
\[
P'(t)=\sum_{n=0}^{s-1}d(n,t).
\]
The empty sum is zero if \(s=0\).

The absolute convergence proved above permits the Cauchy product:
\[
\begin{aligned}
\operatorname{slope}(t)P(t)
&=
 \sum_{n=0}^{\infty}
 \sum_{k=0}^{n}
 (k+1)\operatorname{logRow}(R,w,k)
       \operatorname{gasRow}(R,w,n-k)
       t^k t^{n-k}\\
&=
 \sum_{n=0}^{\infty}
 (n+1)\operatorname{gasRow}(R,w,n+1)t^n\\
&=\sum_{n=0}^{s-1}d(n,t)=P'(t).
\end{aligned}
\]
The middle equality is exactly §6; terms with \(n\ge s\) vanish by
the finite-alphabet gas enumeration.

The source now defines
\[
H(t)=P(t)\exp(-\operatorname{log}(t)).
\]
Its derivative, calculated without dividing by \(P(t)\), is
\[
\begin{aligned}
H'(t)
&=P'(t)e^{-\operatorname{log}(t)}
  -P(t)e^{-\operatorname{log}(t)}
       \operatorname{slope}(t)\\
&=0.
\end{aligned}
\]
On the connected open interval \(L\), \(H\) is constant. Since
\[
P(0)=1,\qquad \operatorname{log}(0)=0,\qquad H(0)=1,
\]
one has
\[
H(1)=1,\qquad
P(1)=\exp(\operatorname{log}(1)).
\]
Finally,
\[
\begin{aligned}
P(1)
 &=\sum_{s:\operatorname{Finset}(\iota)}
        \operatorname{value}(R,w,s),\\
\operatorname{log}(1)
 &=\sum_{m=0}^{\infty}\operatorname{logRow}(R,w,m)
 =\operatorname{logSum}(R,w).
\end{aligned}
\]
Hence
\[
\boxed{
\operatorname{total}(R,w)
 =e^{\operatorname{logSum}(R,w)}>0,
\qquad
\operatorname{Real.log}(\operatorname{total}(R,w))
 =\operatorname{logSum}(R,w).
}
\]
The amplitudes \(w\) need not be nonnegative. Their absolute majorant
supplied convergence; positivity of the total gas is a conclusion of
the calculation. [ODE evaluation][finitelog] · [Finite logarithm assembly][log]

## 8. Passing to the complete address alphabet

For arbitrary \(\iota\), `Gas.price_log` first observes that
\(\operatorname{Hard}(R)\) and \(\operatorname{Tests}(R,X)\) force
every \(X(i)\) to be nonempty: apply `Tests` to \(R(i,i)\).

The preceding per-site input then gives
\[
\sum_{i:\iota}|w(i)|\le n.\mathrm{val}^4\gamma.
\]
The finite-set product budget yields
\[
\begin{aligned}
\sum_{s:\operatorname{Finset}(\iota)}
 |\operatorname{value}(R,w,s)|
&\le
 \sum_{s:\operatorname{Finset}(\iota)}
       \prod_{i\in s}|w(i)|\\
&\le e^{n.\mathrm{val}^4\gamma}.
\end{aligned}
\]
For each finite set of addresses, this follows from
\[
\sum_{s\subseteq D}\prod_{i\in s}|w(i)|
 =\prod_{i\in D}(1+|w(i)|)
 \le \exp\!\left(\sum_{i\in D}|w(i)|\right).
\]
The source's `budget_of_sum` extends this uniform finite-sum bound
to the full `SumBudget`. [Finite-set product proof][product]

Now restrict to a finite address set \(D\), keeping the same relation
and amplitudes:
\[
\operatorname{chosenRel}(R,D,i,j)=R(i.\mathrm{val},j.\mathrm{val}),
\qquad
\operatorname{chosenW}(w,D,i)=w(i.\mathrm{val}).
\]
The source's exact embeddings preserve the occurrence count, all
repeated entries, and the factorial:
\[
\begin{aligned}
\operatorname{boundTo}(R,w,D,z)
 &=
 \begin{cases}
 \operatorname{term}(R,w,z),&\forall j,\ z.2(j)\in D,\\
 0,&\text{otherwise},\end{cases}\\
\operatorname{pickedFrom}(R,w,D,s)
 &=
 \begin{cases}
 \operatorname{value}(R,w,s),&s\subseteq D,\\
 0,&\text{otherwise}.
 \end{cases}
\end{aligned}
\]
The finite-alphabet identity is therefore exactly
\[
\exp\!\left(
 \sum_{z:\operatorname{Clusters}(\iota)}
 \operatorname{boundTo}(R,w,D,z)\right)
 =
 \sum_{s:\operatorname{Finset}(\iota)}
 \operatorname{pickedFrom}(R,w,D,s).
\]

Order the finite sets \(D\) by inclusion. Each fixed cluster has only
finitely many occurring labels, so its `boundTo` term eventually
equals its complete `term`. Each fixed finite set \(s\) is eventually
contained in \(D\). Moreover,
\[
\begin{aligned}
|\operatorname{boundTo}(R,w,D,z)|
 &\le|\operatorname{term}(R,w,z)|,\\
|\operatorname{pickedFrom}(R,w,D,s)|
 &\le|\operatorname{value}(R,w,s)|.
\end{aligned}
\]
The two dominating series were proved summable independently.
Dominated convergence of the two sums and continuity of the real
exponential give
\[
e^{\operatorname{logSum}(R,w)}=\operatorname{total}(R,w).
\]
Thus `price_log` supplies, simultaneously,
\[
\begin{gathered}
\operatorname{SumBudget}
 \bigl(s\mapsto|\operatorname{value}(R,w,s)|,\
       e^{n.\mathrm{val}^4\gamma}\bigr),\\
\operatorname{SumBudget}
 \bigl(z\mapsto|\operatorname{term}(R,w,z)|,\
       n.\mathrm{val}^4\gamma/(1-q)\bigr),\\
\operatorname{total}(R,w)>0,\qquad
\operatorname{Real.log}(\operatorname{total}(R,w))
 =\operatorname{logSum}(R,w).
\end{gathered}
\]
The source uses this directed finite-set limit for arbitrary address
types; no enumeration dropping repeated occurrences is introduced.
[Complete-alphabet proof][log]

## 9. Substitution of the actual unforced amplitudes

Here the source domains change to the physical step. \(G\) is its gauge
group, \(P\) its `Teller`, \(Q:\operatorname{Target}(G,P)\), and \(L\)
the fixed blocking side. The coarse and fine sides are \(c,f\),
\(S:\operatorname{StepData}(c,f)\), \(T:\operatorname{Tube}(G,S)\),
and \(R:\operatorname{Rep}(G,f)\). The real parameters
\(W,s,\mu,C\) and \(o:\operatorname{Target.Order}(G,W)\) are the
source's fixed data in
\[
H:\operatorname{Cash}(W,s,\mu,L,Q,o,C,T,R).
\]
In this physical section, \(X:\operatorname{Coat}(T,F)\) is the
source's full coarse-field chart for a forest \(F\), with
\[
X.x=s,\qquad X.\mathrm{width}=o.K.
\]
The footprint map is written with its full source name
\(H.\mathrm{smallAt}\), to preserve this distinction.

The exact unforced address type and amplitude are
\[
\begin{aligned}
H.\mathrm{ThinP}
 &=
 \{p:\operatorname{Molecule}(S):
    (H.\mathrm{unionP}(p)).\mathrm{Nonempty}
    \ \land\ (\operatorname{roster}(p)).\mathrm{flags}=\varnothing\},\\
H.\mathrm{smallAt}(i)&=H.\mathrm{unionP}(i.\mathrm{val}),\\
H.\mathrm{entries}(X,i)&=H.\mathrm{emerging}(X,i.\mathrm{val}),\\
H.\mathrm{seam}&=\operatorname{blocked}(H.\mathrm{smallAt}),\\
H.\mathrm{trained}(X,z)
 &=\operatorname{term}(H.\mathrm{seam},H.\mathrm{entries}(X),z).
\end{aligned}
\]
These are the actual integrated molecule amplitudes. The relation
\(\operatorname{Hard}(H.\mathrm{seam})\) is `Cash.hardH`, and
\(\operatorname{Tests}(H.\mathrm{seam},H.\mathrm{smallAt})\) is
`Cash.testS`, using the subtype's nonempty footprint.
[Physical address and amplitude][colony] · [Actual logarithm term][fire]

For each fixed natural \(k\), the source majorant is
\[
H.\mathrm{thinPay}(k,i)=H.\mathrm{ours}(0,k,0,0,i.\mathrm{val}).
\]
`coinPay` and `errorPaid` give
\[
\begin{aligned}
|H.\mathrm{entries}(X,i)|
 (1+H.\mathrm{shapeW}(i.\mathrm{val}))^k
 &\le H.\mathrm{thinPay}(k,i),\\
|H.\mathrm{entries}(X,i)|
 &\le H.\mathrm{thinPay}(k,i),
\end{aligned}
\]
because \(H.\mathrm{shapeW}\ge0\).

The first bound is supplied by `Cash.anyF`, which applies the actual
`unitQ` integral estimate and the actual nonzero-address residency
receipt. The source `Cash.charged` uses `Mixed.mixed_hit` on these
same supports and prices. `goods` restricts it injectively to
`ThinP` and only lowers the cover exponent. This is the physical
input to the repeated-cluster argument; no arbitrary positive polymer
amplitudes replace \(H.\mathrm{entries}\).
[Physical amplitude majorant][expenses] · [Same-price hit supplier][salesroot]
· [Restriction and threshold assembly][threshold]

Let the source's \(\operatorname{Renewed}(j,a,\delta,\delta',H)\)
receipt hold. Here \(j\) is a fixed natural order, \(a\ge0\),
\(\delta,\delta'>0\), and
\[
a+\delta'+\delta\le Q.\mathrm{exp}.
\]
Its `shift` field is exactly
\[
\operatorname{Ready}\!\left(
 H.\mathrm{smallAt},\operatorname{radiusB}(s),
 H.\mathrm{thinPay}(j),
 a+\delta',Q.\mathrm{overture}(L,\mu,s,j),\delta,\frac12
 \right).
\]
The source `Price.permit`, with the preceding actual-amplitude
inequality, replaces the nonnegative majorant by
\(|H.\mathrm{entries}(X,i)|\) while preserving every other parameter.
Since \(a+\delta'\ge0\), §8 applies to this literal gas.

Writing the complete source sums, the resulting identity is
\[
\begin{aligned}
&\operatorname{Real.log}\!\left(
 \sum_{A:\operatorname{Finset}(H.\mathrm{ThinP})}
 \operatorname{value}
 (H.\mathrm{seam},H.\mathrm{entries}(X),A)\right)\\
&\quad=
 \sum_{z:\operatorname{Clusters}(H.\mathrm{ThinP})}
 \frac{\operatorname{coefficient}(H.\mathrm{seam},z.2)}
      {(z.1+1)!}
 \prod_{i:\operatorname{Option}(\operatorname{Fin}(z.1))}
 H.\mathrm{entries}(X,z.2(i)).
\end{aligned}
\]
The gas inside \(\operatorname{Real.log}\) is strictly positive,
and both relevant absolute sums converge.

Their explicit budgets at this period are
\[
\begin{aligned}
\sum_{A:\operatorname{Finset}(H.\mathrm{ThinP})}
 \left|\operatorname{value}
 (H.\mathrm{seam},H.\mathrm{entries}(X),A)\right|
 &\le
 e^{c.\mathrm{val}^4 Q.\mathrm{overture}(L,\mu,s,j)},\\
\sum_{z:\operatorname{Clusters}(H.\mathrm{ThinP})}
 |H.\mathrm{trained}(X,z)|
 &\le
 2c.\mathrm{val}^4 Q.\mathrm{overture}(L,\mu,s,j).
\end{aligned}
\]
The factor two is exactly \((1-\tfrac12)^{-1}\).
This paragraph is the direct substitution of `errorPaid`,
`Renewed.shift`, `permit`, `hardH`, and `testS`
into `price_log`. [Renewed receipt][fire] · [Price restriction][prices]
· [Exact real identity][log]

`Target.certify` supplies the eventual \(1/2\) threshold from the
strictly negative \(Q.\mathrm{rate}\). In `Cash.anew`, the
quantifier order is: fix \(Q,L,\mu>0,j,a,\delta,\delta'\) and the
specified order/cost data; then take a sufficiently large scale
parameter; then allow arbitrary coarse/fine sides, tube, representation,
and `Cash` receipt. The scale threshold is independent of those
period choices. [Threshold producer and uniform assembly][threshold]
· [All-period Renewed assembly][fire]

## 10. The source's polynomially marked repeated-cluster tail

### 10.1 The actual majorant inherited by a Captain

Fix the source's `Captain` \(N\) for the same \(H\), with natural
orders \(j,k\). Its conduit is
\[
N.\mathrm{conduit}:
 \operatorname{Utopia}(H,j,v,d,r,C',\chi),
\]
where \(v,d,r,C'\) are its real probe and price parameters and
\(\chi:\operatorname{Chi}\) its fixed chart data. The additional
Captain parameters \(Y,A,b,B,q\) are real; its contract retains
\[
\begin{gathered}
N.\mathrm{oboe}:
 \operatorname{Oboe}(H,j,v,B,k,A,b,N.\mathrm{conduit}),\\
q\ge0,\quad Y\ge0,\quad \operatorname{Pressure.temp}(s)\le Y,\quad
v>0,\quad B\ge0,\\
N.\mathrm{weigh}:\operatorname{Sailor}(G,Y,q,j),\qquad jq\le v.
\end{gathered}
\]
These are the source's actual analytic receipts. The combinatorial
calculation below does not create them. [Captain contract and assembly][captains]

For a molecule \(p\), the conduit price is the literal source function
\[
N.\mathrm{conduit.meant}(p,k)
 =
 \begin{cases}
 \displaystyle
 \left(\prod_{i\in p}N.\mathrm{conduit.fare}(i)\right)
 (1+H.\mathrm{shapeW}(p))^k,
   &H.\mathrm{ticketsP}(0,0,0,p),\\
 0,&\text{otherwise}.
 \end{cases}
\]
The `fare` retains the source's packet, optional, and warning
prices; `Lambent.paid` invokes `Mixed.mixed_hit` with the
conduit's actual `lives` and `accrues` receipts. It gives
\[
\operatorname{Ac.Hit}\!\left(
 H.\mathrm{unionP},\operatorname{radiusB}(s),
 [p\mapsto N.\mathrm{conduit.meant}(p,k)],
 Q.\mathrm{exp},Q.\mathrm{overture}(L,\mu,s,k)\right).
\]
The source also proves
\(N.\mathrm{conduit.meant}(p,k)\ge0\).
[Conduit price and actual hit invocation][lambent]

The exact repeated-cluster majorants are
\[
\begin{aligned}
N.\mathrm{stone}(i)
 &=2^j\bigl(B\,N.\mathrm{conduit.meant}(i.\mathrm{val},k)\bigr),\\
N.\mathrm{design}(z)
 &=\operatorname{clusters}(H.\mathrm{seam},N.\mathrm{stone},z.2),\\
\operatorname{reachability}(z)
 &=\operatorname{unionOf}(H.\mathrm{smallAt},z.2),\\
\operatorname{shiftG}(s)&=4(2\operatorname{radiusB}(s)+1),\\
N.\mathrm{mark\Phi}(z,p)
 &=
 \left(
 4(2\operatorname{radiusB}(s)+1)
 \bigl(1+\operatorname{coverNumber}
   (\operatorname{radiusB}(s),\operatorname{reachability}(z))\bigr)
 \right)^{pj}
 N.\mathrm{design}(z).
\end{aligned}
\]
Here \(z:\operatorname{Clusters}(H.\mathrm{ThinP})\), and \(p\)
is the natural polynomial-mark order used in `Armada.applies`.
All occurrences in \(N.\mathrm{design}\) have their full
\(1/(z.1+1)!\) normalization. [Exact majorants][embroidery]
· [Geometric shift factor][hem]

### 10.2 Two explicit cover reserves

The source's reserve is \(i>0\), and the requested final cover
exponent is \(a\ge0\). Its two prices are
\[
\begin{aligned}
\operatorname{salary}(Q,L,\mu,B,s,j,k)
 &=(1+2^jB)Q.\mathrm{overture}(L,\mu,s,k),\\
\operatorname{collars}(G,i,s,j,p)
 &=
 \bigl(4(2\operatorname{radiusB}(s)+1)\bigr)^{pj}
 i^{-pj}(pj)!\,e^i.
\end{aligned}
\]
The second equality expands the source
\(\operatorname{Reserves.polyPrice}(i,pj)=i^{-pj}(pj)!e^i\).

An \(\operatorname{Armada}(Q,L,\mu,a,s,i,B,j,k)\) receipt requires
\[
\begin{gathered}
a\ge0,\quad i>0,\quad a+2i\le Q.\mathrm{exp},\quad
Q.\mathrm{overture}(L,\mu,s,k)>0,\\
\frac{
 4(2\operatorname{radiusB}(s)+1)^4
 (1+2^jB)Q.\mathrm{overture}(L,\mu,s,k)}
 {i}\le\frac12.
\end{gathered}
\]
The factor \(2\operatorname{radiusB}(s)+1\) is the expanded
\(\operatorname{radiusB}(s)+\operatorname{radiusB}(s)+1\).

`purchases` first restricts `conduit.paid` injectively to
\(H.\mathrm{ThinP}\), multiplies by \(2^jB\), and lowers its cover
exponent to \(a+2i\). Its total price is bounded by
\[
2^jB\,Q.\mathrm{overture}(L,\mu,s,k)
 \le
(1+2^jB)Q.\mathrm{overture}(L,\mu,s,k).
\]
It therefore supplies exactly
\[
\operatorname{Ready}\!\left(
 H.\mathrm{smallAt},\operatorname{radiusB}(s),N.\mathrm{stone},
 a+i,\operatorname{salary}(Q,L,\mu,B,s,j,k),i,\frac12
 \right).
\]
The first reserve \(i\) is the parent/child exponential reserve of §2.
[Armada requirements and purchases proof][armada]

Apply `log_hit_tail` at exponent \(a+i\). For every site \(x\)
and natural tail cutoff \(n\),
\[
\begin{aligned}
&\sum_{z:\operatorname{Clusters}(H.\mathrm{ThinP})}
 \mathbf1_{\{n\le z.1,\ x\in\operatorname{reachability}(z)\}}
 N.\mathrm{design}(z)
 e^{(a+i)\operatorname{coverNumber}
       (\operatorname{radiusB}(s),\operatorname{reachability}(z))}\\
&\quad\le
 2(1+2^jB)Q.\mathrm{overture}(L,\mu,s,k)
       \left(\frac12\right)^n.
\end{aligned}
\]

The second reserve \(i\) pays the full polynomial on the union.
For every nonnegative source argument \(t\),
\[
\begin{aligned}
(1+t)^{pj}
 &=i^{-pj}\bigl(i(1+t)\bigr)^{pj}\\
 &\le i^{-pj}(pj)!\,e^{i(1+t)}\\
 &=i^{-pj}(pj)!\,e^i e^{it}.
\end{aligned}
\]
This is the source's `polynomial_cost`.
Insert
\[
t=\operatorname{coverNumber}
   (\operatorname{radiusB}(s),\operatorname{reachability}(z)),
\]
multiply by the nonnegative \(N.\mathrm{design}(z)e^{at}\),
and retain the complete \(\operatorname{shiftG}(s)^{pj}\) factor.
The result of `Armada.applies` is the exact `SumBudget`
\[
\boxed{
\begin{aligned}
&\sum_{z:\operatorname{Clusters}(H.\mathrm{ThinP})}
 \mathbf1_{\{n\le z.1,\ x\in\operatorname{reachability}(z)\}}
 N.\mathrm{mark\Phi}(z,p)
 e^{a\operatorname{coverNumber}
       (\operatorname{radiusB}(s),\operatorname{reachability}(z))}\\
&\quad\le
 2\bigl(4(2\operatorname{radiusB}(s)+1)\bigr)^{pj}
 i^{-pj}(pj)!\,e^i
 (1+2^jB)Q.\mathrm{overture}(L,\mu,s,k)
 \left(\frac12\right)^n .
\end{aligned}}
\]
Every polynomial factor and every factorial is visible. There is no
volume factor in this site-hit estimate.
[Polynomial-cost proof][basic] · [Mark price][reserves]
· [Actual marked-tail proof][armada]

### 10.3 The eventual threshold and its quantifier order

The source's \(\operatorname{Rate}(G,L,a,w)\) means exactly
\[
\forall v>a,\quad
\text{for all sufficiently large }s,\quad
|w(s)|\le \operatorname{betaF}(G,s,L)^v.
\]
Here \(v\) is the locally quantified exponent in the `Rate`
definition. It is independent of the Captain probe parameter with
the same source name. A `Rate 0` receipt does not assert that the
function is bounded by a constant.

For fixed \(Q,L,\mu>0,a,j,k\) with
\[
0\le a<Q.\mathrm{exp},
\]
and a source balance function \(B:\mathbb R\to\mathbb R\) satisfying
\(\operatorname{Rate}(G,L,0,B)\), `Armada.ensemble` chooses
\[
i=\frac{Q.\mathrm{exp}-a}{2}>0,\qquad a+2i=Q.\mathrm{exp}.
\]
It uses
\[
\begin{aligned}
&\operatorname{Rate}(G,L,0,\operatorname{shiftG}),\\
&\operatorname{Rate}\!\left(
 G,L,0,[s\mapsto(2\operatorname{radiusB}(s)+1)^4]\right),\\
&\operatorname{Rate}\!\left(
 G,L,Q.\mathrm{rate},
 [s\mapsto(1+2^jB(s))Q.\mathrm{overture}(L,\mu,s,k)]\right).
\end{aligned}
\]
Consequently the entire degree price has
\(\operatorname{Rate}(G,L,Q.\mathrm{rate})\).
Since \(Q.\mathrm{rate}<0\), `Rate.below` makes it at most \(1/2\)
for sufficiently large \(s\). Positivity of the overture is supplied
on the same tail.

The output order is
\[
\begin{gathered}
\exists i>0,\quad
\forall p,n:\mathbb N,\quad
\operatorname{Rate}\!\left(
 G,L,Q.\mathrm{rate},\
 s\longmapsto
 2\bigl(4(2\operatorname{radiusB}(s)+1)\bigr)^{pj}
 i^{-pj}(pj)!\,e^i\right.\\
\left.\hspace{50mm}\cdot
 (1+2^jB(s))Q.\mathrm{overture}(L,\mu,s,k)
 \left(\frac12\right)^n\right),\\
\text{and for all sufficiently large }s,\quad
\operatorname{Armada}(Q,L,\mu,a,s,i,B(s),j,k).
\end{gathered}
\]
The eventual Armada condition itself is independent of the later
mark and tail orders \(p,n\). The explicit inequality in §10.2 is
then valid for all those orders. The individual `Rate` thresholds
may depend on \(p,n\) and the strictly larger requested exponent \(v\);
the source does not supply one threshold for all such rate demands.

The physical `Captain.entrance` has its own earlier order:
a lower blocking-side threshold is chosen first; then an allowed
blocking side, patch, fixed jet order and chart, \(W>0,\mu>0\), and
`Target.Order`; then the price constants/functions and natural \(k\);
then an eventual scale tail; only after that are all periods,
step data `S` and tubes `T` quantified, with the explicit conditions
`S.patch = D` and `Stamp T`; these precede the arbitrary
`R : Rep G f`, `C' : ℝ`, and `H : Cash W x μ L Q o C' T R`.
This preserves the independence from period that the
Armada calculation needs. The nonlinear `Oboe.ell` and probe
producers supplying that entrance remain separately audited inputs.
[Rate definition and strict-decay lemma][numerics]
· [Armada quantifiers][armada] · [Captain entrance][captains]

## 11. What this unit establishes, and the remaining producer boundaries

| Statement | Derived here | Dependence retained |
|---|---|---|
| Numbered forest budget | Parent-map factorial, substochastic elimination, exact exponent cancellation | Per-address `Ac.Hit`, \(\gamma,\delta>0\) |
| Connected coefficient bound | Full breadth-first graph partition and alternating interval cancellation | Actual edge set \(\operatorname{pot}(R,z)\) |
| `log_hit_tail` | Arbitrary root, exact \((m+1)!\), actual union cover, complete geometric tail | `Tests`, `Ready`, \(a\ge0\) |
| Real gas/log identity | Graph-component recurrence, finite polynomial differential equation, both directed limits | `Hard` and the proved absolute majorant |
| Actual unforced gas | Literal substitution of `H.entries` and `H.seam` | Same `Cash` physical prices and `Renewed` receipt |
| Polynomially marked tail | Full \(\operatorname{shiftG}^{pj}i^{-pj}(pj)!e^i\) price and \(2^{-n}\) decay | Actual `Captain` conduit, its hit receipt, and `Armada` |
| Period uniformity | Site-hit bounds have no volume factor; threshold order retained | Fixed orders/parameters and their source rate receipts |
| Unrooted normalization | Exact finite-period summability and positivity | Explicit \(c.\mathrm{val}^4\) dependence remains |

The connected-source propagation unit studies `Mixed.mixed_hit`
and its physical price assembly; the large-field producer unit studies
the joint warning and packet/integral bounds. Their full transitive
suppliers are not silently reproved by invoking their receipts here.

The following remain outside this unit's derivation:

- The nonlinear analytic producers of the actual `Captain`,
  including `Oboe.ell`, the full angular probe estimates, and their
  derivative-domain obligations.
- The later conversion of the polynomially marked cluster majorants
  into every requested derivative of the actual restored activity.
  `Armada.applies` supplies the displayed majorant budget.
- The full forced-output restoration and scalar compensation identity
  implemented in `CONNECTED_LOG_IDENTITY`. Its price consumer
  `Price.output` uses the present logarithm and per-site bounds but
  also needs its separate exact reindexing and restoration proofs.
- Complex logarithm branches or complex-amplitude gas positivity.
  The identity proved here is for the source's real amplitudes.

The connected logarithm's numbered-occurrence normalization is
\(1/(m+1)!\). The later merging exponential has the different source
type
\[
\operatorname{Multiple.Reps}(\iota)
 =\sum_{s:\operatorname{Finset}(\iota)}(s\to\mathbb N),
\]
and literal weight
\[
\operatorname{Multiple.manyW}(w,r)
 =\prod_{i:r.1}
   \frac{w(i.\mathrm{val})^{r.2(i)+1}}{(r.2(i)+1)!}.
\]
Its stored natural number is one less than the positive multiplicity.
This unit records that boundary so the two factorial normalizations
are not interchanged; it does not claim to derive the full merging
exponential. [Merging multiplicity definition][copies]
· [Separate restoration consumer][prices]

The registry verifies source identity, literal declarations, and
referential edges. Direct source-proof inspection, that lexical check,
and the official Lean replay have separate scopes. None alone asserts
that all analytic suppliers of the October construction have now been
independently reconstructed.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[activities]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Activities.lean
[support]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Support.lean
[basic]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Basic.lean
[ursell]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Ursell.lean
[clusters]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Clusters.lean
[weigh]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Weigh.lean
[forest]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Forest.lean
[animals]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Animals.lean
[parent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Parent.lean
[actree]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ac/Tree.lean
[fill]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Corona/Fill.lean
[array]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Array.lean
[breadth]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Breadth.lean
[graph]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Graph.lean
[partition]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Partition.lean
[coef]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Coef.lean
[gas]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Gas.lean
[product]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Product.lean
[finitelog]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/FiniteLog.lean
[log]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Log.lean
[prices]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Prices.lean
[colony]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Colony.lean
[fire]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fire.lean
[expenses]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Expenses.lean
[salesroot]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/SalesRoot.lean
[threshold]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Threshold.lean
[captains]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Captains.lean
[lambent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Lambent.lean
[embroidery]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Embroidery.lean
[hem]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Hem.lean
[armada]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Armada.lean
[reserves]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Reserves.lean
[numerics]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean
[copies]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Copies.lean
