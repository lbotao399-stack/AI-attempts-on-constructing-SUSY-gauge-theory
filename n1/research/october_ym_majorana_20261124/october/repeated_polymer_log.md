# Repeated polymers in the October finite-torus logarithm

**The two factorials.** At torus side $n\ge1$, an address $i$ has a nonempty set of lattice sites $X_i$ and a real activity $w_i$. The incompatibility relation is $R(i,j)\iff i=j\ \text{or}\ X_i\cap X_j\ne\varnothing$. The partition sum counts each compatible set of distinct addresses once. In its logarithm, a tuple $z$ assigns addresses to $r\ge1$ numbered occurrences, allowing repetitions. Let $E(z)$ contain the unordered pairs of distinct occurrences with incompatible addresses. The October term is
$$
\operatorname{term}(R,w,z)=
\frac{\prod_{h=1}^{r}w_{z(h)}}{r!}
\sum_{\substack{G\subseteq E(z)\\G\text{ connected on all }r\text{ occurrences}}}(-1)^{|G|}.
$$
At $r=1$ the empty edge set contributes $1$. For fixed positive multiplicities $m_i$ there are $r!/\prod_i m_i!$ orderings with identical graph mass. Thus the coefficient of $\prod_i w_i^{m_i}$ is the signed connected-graph mass divided by $\prod_i m_i!$. [Signed graph mass](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Graph.lean#L22-L31) · [Occurrence incompatibility and relabeling](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Ursell.lean#L22-L96) · [Gas value](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Gas.lean#L11-L19) · [Numbered term](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/FiniteLog.lean#L22-L30)

At the later exponential restoration, the address is an entire cluster. A finite set records the distinct cluster addresses and its counter at $i$ records $m_i-1$. For absolutely summable restoration weights $w$, expansion of $\exp(\sum_i w_i)$ gives $\prod_i w_i^{m_i}/m_i!$ on that multiset. Every member of the selected finite forced set occurs once. Copies of a repeated address share its nonempty footprint and belong to the same connected component, so this product splits over components with no further factorial. [Exponential](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Exponential.lean#L118-L140) · [Forced factors](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Repeats.lean#L45-L91) · [Component factorization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Repeats.lean#L143-L177)

**Convergence and the logarithm.** Let $B$ be the lattice covering radius and $\operatorname{coverNumber}_B(X)$ the minimum number of radius-$B$ balls with connected union covering $X$. The source assumes $a\ge0$, $\gamma,\delta>0$ and
$$
\frac{4(2B+1)^4\gamma}{\delta}\le q<1,\qquad
\sum_{\substack{i:\ x\in X_i\\\text{polymer addresses}}}|w_i|
e^{(a+\delta)\operatorname{coverNumber}_B(X_i)}\le\gamma
\quad\text{at every site }x .
$$
The site sums are summable. Fix a root and a tie-breaking order. Connected graphs with the same breadth-first parent tree form an edge-set interval. If it has $d$ optional edges, its signed sum is $(-1)^{r-1}(1-1)^d$, leaving at most one unit per tree. With $m=r-1$ nonroot occurrences, a parent with $h$ children costs $h!$ through $(\delta\operatorname{coverNumber}_B X)^h\le h!e^{\delta\operatorname{coverNumber}_B X}$. Summing over all parent assignments gives
$$
\frac{1}{m!}
\sum_{\substack{p:\{1,\ldots,m\}\to\{0,\ldots,m\}\\\text{parent assignments}}}
\prod_{j=0}^{m}|p^{-1}(j)|!
=\sum_{\substack{h_0+\cdots+h_m=m\\\text{nonnegative child counts}}}1
=\binom{2m}{m}\le4^m .
$$
Each overlap uses at most $(2B+1)^4\gamma/\delta$ after consuming the exponent reserve. This gives the degree price above. [Graph cancellation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Graph.lean#L113-L149) · [Parent count](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Parent.lean#L168-L193) · [Forest estimate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Weigh.lean#L192-L228)

Summing the root labels over the physical torus gives
$$
\sum_{\substack{z:\,|z|=r\\\text{numbered tuples}}}|\operatorname{term}(R,w,z)|
\le n^4\gamma q^{r-1},\qquad
\sum_{\substack{|z|\ge r,\ x\in\bigcup_h X_{z(h)}\\\text{numbered tuples}}}
 |\operatorname{term}(R,w,z)|e^{a\operatorname{coverNumber}_B(\bigcup_h X_{z(h)})}
\le\frac{\gamma q^{r-1}}{1-q}.
$$
The absolute partition sum is at most $e^{n^4\gamma}$. [Cover](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Support.lean#L53-L75) · [Site hypothesis](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ac/Tree.lean#L12-L14) · [Threshold](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Forest.lean#L30-L36) · [Degree price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Weigh.lean#L45-L52) · [Pinned tail](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Clusters.lean#L224-L243) · [Volume factor](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/FiniteLog.lean#L35-L57)

On a finite alphabet, the component containing the distinguished occurrence gives the exact coefficient recurrence
$$
(m+1)\operatorname{gasRow}(m+1)=
\sum_{\substack{0\le j\le m\\\text{other occurrences in the distinguished component}}}
(j+1)\operatorname{logRow}(j)\operatorname{gasRow}(m-j).
$$
Here $\operatorname{gasRow}(m)$ is the degree-$m$ coefficient of the partition polynomial $P(t)$ at activities $tw_i$, and $\operatorname{logRow}(j)$ multiplies $t^{j+1}$ in the connected series $L(t)$. The geometric bound allows differentiation on $|t|<(1+q^{-1})/2$. The recurrence gives $P'=PL'$, hence $(Pe^{-L})'=0$ and $P(0)e^{-L(0)}=1$. Evaluating at $1$ and taking the directed limit over finite alphabets by absolute domination gives $\operatorname{total}(R,w)=e^{\operatorname{logSum}(R,w)}>0$. At a fixed gauge field the construction applies this to the unforced activities after the flag and exclusion masks. With forced terms present, the covered sum equals the unforced bulk exponential times a residual signed sum. [Recurrence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Coef.lean#L129-L139) · [Differential equation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/FiniteLog.lean#L66-L144) · [Limit over finite alphabets](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Log.lean#L114-L149) · [Field-dependent activity bounds](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/ALL_FIELD_PRERESET_ATLAS/Entry.lean#L90-L109) · [Bulk factor and signed residual](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Covered.lean#L170-L185) · [Unforced and covered identities](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/ALL_FIELD_PRERESET_ATLAS/Scroll.lean#L80-L119)

**Three-polymer calculation.** Give the supports $\{0\},\{0,e_1\},\{e_1\}$ the signed weights $w_1,w_2,w_3$, where $e_1$ is one coordinate step modulo $n$. Each support has covering number $1$ at radius $B=1$. Taking $a=0$, $\delta=1$, $\gamma=1/648$, $q=1/2$ and $|w_i|\le1/(1944e)$ gives a site sum at most $3e/(1944e)=1/648$ and degree price $4\cdot3^4/648=1/2$ for every $n$.

For $n\ge2$ the only compatible pair consists of the first and third addresses. Therefore
$$
\operatorname{total}=(1+w_1)(1+w_3)+w_2,\qquad
\log\operatorname{total}=\log(1+w_1)+\log(1+w_3)
+\log\!\left(1+\frac{w_2}{(1+w_1)(1+w_3)}\right).
$$
Square brackets extract the indicated monomial coefficient. For $j\ge1$, expanding the last logarithm at degree $j$ in $w_2$ and both factors $(1+w_i)^{-j}$ gives
$$
[w_1^i w_2^j w_3^k]\log\operatorname{total}
=\frac{(-1)^{i+j+k-1}}{j}
\binom{i+j-1}{i}\binom{k+j-1}{k}.
$$
At $j=0$, mixed monomials $w_1^i w_3^k$ with $i,k>0$ have coefficient zero. A single address repeated $r\ge1$ times has coefficient $(-1)^{r-1}/r$, hence labelled graph mass $(-1)^{r-1}(r-1)!$. On the one-site torus all three footprints coincide, so for $r=i+j+k\ge1$,
$$
\operatorname{total}=1+w_1+w_2+w_3,\qquad
[w_1^i w_2^j w_3^k]\log\operatorname{total}
=\frac{(-1)^{r-1}(r-1)!}{i!j!k!}.
$$
For example $[w_1w_2^2w_3]\log\operatorname{total}=-2$ at $n\ge2$ and $-3$ at $n=1$. Independent enumeration of all numbered tuples and the signed connected edge subsets gives all 83 coefficients through degree six on each of sides 1, 2 and 3. [Exact enumeration](verify_repeated_polymer_log.py)
