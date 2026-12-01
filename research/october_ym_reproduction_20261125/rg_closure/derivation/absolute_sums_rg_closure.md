# October Yang–Mills: repeated logarithms and complete forced-activity closure

Task: [Issue 112, october-pure-reproduction][task]. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, agent rg_closure_derivation.
Date: 25 November 2026. Immediate project input: PR 113 at
b2ba9e673f985dfd852b977a58725540593ff1a6. Original main input:
682f6360f0271a86f725d44f710d76970e974520. Route: October pure Wilson
Yang–Mills. Milestone interfaces C15–C18 are explanatory only; no
supersymmetric milestone or score is changed.

Source: yang-mills-group/YM at
b379615f559643d30b49fb2e05e1efb83d755fc8, package
submissions/openai-20261028/submission. Corresponding original archive:
yang-mills-group/OpenAI-YM-20261028 at
3456e5e75cf8d4cd558955a5c7638fba2d68f464.

## Scope and result

This note reconstructs an analytic part of the October renormalization
group closure: the complete repeated-address logarithm and the following
forced-component estimate, including all factorials, support weights,
and positive multiplicities. It is self-contained and uses the pinned
original source directly.

The principal sufficient condition is

\[
0<\gamma,\quad 0<\delta,\quad
\frac{4(B+B+1)^4\gamma}{\delta}\leq q<1,
\]

together with the full per-site weighted bound stated in Section 1.
Its conclusion is

\[
\boxed{
\sum_{k=m}^{\infty}
\sum_{\substack{z:\operatorname{Option}(\operatorname{Fin}k)\to\iota\\
x\in\operatorname{unionOf}(X,z)}}
\operatorname{clusters}(R,w,z)
e^{a\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))}
\leq\frac{\gamma q^m}{1-q}.}
\tag{1}
\]

The tuple has k+1 occurrences, including equal addresses at distinct
occurrences. The lower endpoint k=m is included. After the complete
forced restoration, the literal source-free physical estimate is

\[
\boxed{
\operatorname{armK}(Q,L,\mu,x,m,j)
=40\,2^{-m}e^{-Q.\operatorname{mark}(L,\mu,x)}
Q.\operatorname{overture}(L,\mu,x,j).}
\tag{2}
\]

Sections 2–9 prove the abstract implications and the exact constants.
Sections 10–12 identify their physical suppliers and source extension.

**Verification status.** This is a source-grounded analytic proof
reconstruction. Independent finite combinatorial checks have their own
receipt; they do not prove infinite sums or cutoff uniformity. No fresh
kernel replay or complete independent derivation of the continuum
construction is asserted here. In particular, the physical integral
estimates which supply the weights remain explicit prerequisites.

## 1. The norm that the nonlinear map must preserve

The source's n is a side type for the finite periodic four-dimensional
lattice. Site n is its set of sites. The address type ι retains every
label even if two labels have identical support. The source function
X assigns each label i its complete finite support X i. B is a
nonnegative integer covering radius. The source's coverNumber B Y
is defined using a connected B-cover of the support Y.

The geometric estimate used below is

\[
|Y|\leq (B+B+1)^4\operatorname{coverNumber}(B,Y).
\tag{3}
\]

It holds on the actual periodic lattice, including wrapping supports.
The explicit factor is Animals.ballCost B. No injective coordinate
placement is required. [Animals; Weigh.kernel_sum][animals]

For a real exponent a the source defines

\[
\operatorname{currency}(B,a,Y)
=e^{a\operatorname{coverNumber}(B,Y)}.
\tag{4}
\]

For nonnegative weights w, Ac.Hit X B w (a+δ) γ means that, at
every site x, the full label sum is summable and

\[
\sum_{i:\,x\in X i}
w(i)e^{(a+\delta)\operatorname{coverNumber}(B,X i)}
\leq\gamma.
\tag{5}
\]

SumBudget contains nonnegativity, summability, and the numerical
inequality, all three. The proof below obtains the infinite-label result
from bounds on every finite subsum. [Activities.SumBudget; Ac.Hit][activities]

Together with w≥0, (5) and the inequalities before (1) are exactly
Trees.Ready X B w a γ δ q. For the whole-support-weighted conclusion
we also require a≥0. [Forest.Ready][forest]

The source conflict relation R satisfies

\[
R(i,j)\ \Longrightarrow\ X i\cap X j\ne\varnothing.
\tag{6}
\]

This is Ursell.Tests. The actual gas identity additionally requires
R to be symmetric and to satisfy R(i,i). The standard source instance
blocked X means equal addresses or intersecting supports.
[Ursell; Clusters.Tests][ursell]

## 2. One support-exponent reserve pays arbitrary branching

The source's overlapWeight X B w a Y i equals
w(i)currency(B,a,X i) when X i meets Y, and zero otherwise.
Equation (5) gives

\[
\begin{aligned}
&\sum_{i:\,X i\cap Y\ne\varnothing}
w(i)e^{(a+\delta)\operatorname{coverNumber}(B,X i)}
\\
&\leq
\sum_{y\in Y}\sum_{i:\,y\in X i}
w(i)e^{(a+\delta)\operatorname{coverNumber}(B,X i)}
\\
&\leq |Y|\gamma
\leq (B+B+1)^4\gamma\operatorname{coverNumber}(B,Y).
\end{aligned}
\tag{7}
\]

The first step may count a label more than once. Nonnegativity makes it
an upper bound.

The source defines

\[
\begin{aligned}
\operatorname{stretch}(B,\gamma,\delta)
&=\frac{(B+B+1)^4\gamma}{\delta},\\
\operatorname{fanPrice}(B,\delta,Y)
&=\max\{\delta\operatorname{coverNumber}(B,Y),1\},\\
\operatorname{kernel}(X,B,w,a,\gamma,\delta,Y,i)
&=
\frac{\operatorname{overlapWeight}(X,B,w,a+\delta,Y,i)}
{\operatorname{stretch}(B,\gamma,\delta)
 \operatorname{fanPrice}(B,\delta,Y)}.
\end{aligned}
\tag{8}
\]

The denominator is positive, also for empty Y. Equations (7)–(8) give

\[
\operatorname{kernel}(X,B,w,a,\gamma,\delta,Y,i)\geq0,\qquad
\sum_i\operatorname{kernel}(X,B,w,a,\gamma,\delta,Y,i)\leq1.
\tag{9}
\]

These are majorant weights, not an independence assertion for physical
gauge fields. [Weigh.kernel_sum][weigh]

For every k≥0,

\[
\operatorname{fanPrice}(B,\delta,Y)^k
\leq k!\operatorname{currency}(B,\delta,Y).
\tag{10}
\]

If δ coverNumber(B,Y)≥1, divide by k! and use the kth term of the
nonnegative exponential series. If δ coverNumber(B,Y)≤1, the left
side is one, and both k! and the exponential on the right are at least
one. Thus one reserve δ pays any number k of children at a parent,
with the precise factorial k!. [Weigh.pays_fan][weigh]

## 3. The factor 4 is a computed entropy constant

There are m nonroot occurrence positions Fin m and one external root
none. The source parent map is p:Fin m→Option(Fin m).
The source's children p i counts occurrences having parent i, and

\[
\operatorname{fanout}(p)
=\prod_{i\in\operatorname{Option}(\operatorname{Fin}m)}
(\operatorname{children}(p,i))!.
\tag{11}
\]

Sum temporarily over every parent map, including cyclic maps. For fixed
child counts summing to m, the number of assignments is m! divided by
the product of the child-count factorials. Multiplication by fanout
cancels that denominator. There are \(\binom{2m}{m}\) weak compositions
of m into m+1 child counts. Consequently

\[
\begin{aligned}
\sum_p\operatorname{fanout}(p)
&=m!\binom{2m}{m}\\
&\leq m!\sum_{k=0}^{2m}\binom{2m}{k}
=m!4^m.
\end{aligned}
\tag{12}
\]

These are Parent.total_fanout and parent_fanout. The actual tree subset
can only decrease this nonnegative sum. Therefore the source's

\[
\operatorname{degreePrice}(B,\gamma,\delta)
=4\operatorname{stretch}(B,\gamma,\delta)
=\frac{4(B+B+1)^4\gamma}{\delta}
\tag{13}
\]

has an explicit combinatorial derivation. [Parent][parent]

## 4. Sum the full labelled forests

Ranked p means that an integer rank decreases at every nonroot parent
step. Sprouts adds intersection of every child's support with its
parent's support. The external root carries Y; an internal parent j
carries X(z j). This is the source's installed X Y z.

The source weight is

\[
\operatorname{forestWeight}(X,B,w,a,Y,p,z)=
\begin{cases}
\displaystyle\frac1{m!}\prod_{i\in\operatorname{Fin}m}
w(z i)\operatorname{currency}(B,a,X(z i)),
&\text{if Sprouts holds},\\
0,&\text{otherwise}.
\end{cases}
\tag{14}
\]

Repeated labels are allowed. For a ranked parent map, summing the product
of the kernel factors in (8) over all labels gives at most one:
choose a remaining vertex of maximal rank, sum its label by (9), and
remove it. It is not a parent of any remaining vertex. Repeating ends
at the empty product one. This is Parent.substochastic.

For each individual factor the exact identity is

\[
\begin{aligned}
&\operatorname{overlapWeight}(X,B,w,a,Y,i)
 \operatorname{currency}(B,\delta,X i)\\
&=\operatorname{stretch}(B,\gamma,\delta)
  \operatorname{fanPrice}(B,\delta,Y)
  \operatorname{kernel}(X,B,w,a,\gamma,\delta,Y,i).
\end{aligned}
\tag{15}
\]

Multiply (15) over m children. Apply (10) at each parent with k equal
to that parent's number of children. Every nonroot reserve currency
cancels its counterpart on the left. The external-root currency remains.
Thus

\[
\sum_z\operatorname{forestWeight}(X,B,w,a,Y,p,z)
\leq
\operatorname{currency}(B,\delta,Y)
\frac{\operatorname{stretch}(B,\gamma,\delta)^m
      \operatorname{fanout}(p)}{m!}.
\tag{16}
\]

Equations (12)–(16) yield

\[
\begin{aligned}
\sum_{p,z}\operatorname{forestWeight}(X,B,w,a,Y,p,z)
&\leq \operatorname{currency}(B,\delta,Y)
      \operatorname{degreePrice}(B,\gamma,\delta)^m\\
&\leq\operatorname{currency}(B,\delta,Y)q^m.
\end{aligned}
\tag{17}
\]

The derivation first holds for every finite alphabet D. Any finite
collection of complete labelled forests uses a finite union of labels.
Apply (17) to that union. A uniform bound on all finite subsums of
nonnegative numbers implies summability and the same infinite-alphabet
bound. There is no lattice-volume factor in (17).
[Weigh.trees_afford; Array.budget_assignments; Forest.forest_at][weigh]

## 5. Connected graphs must cancel before taking absolute values

For the nonempty tuple z:Option(Fin m)→ι, pot R z is its actual
conflict graph on occurrence positions. For the physical hard relation,
equal labels at two different positions conflict. The more general
abstract Tests condition (6) alone does not require reflexivity.
The source coefficient is

\[
\operatorname{coefficient}(R,z)=
\sum_{\substack{g\subseteq\operatorname{pot}(R,z)\\g\ \mathrm{connected}}}
(-1)^{|g|}.
\tag{18}
\]

Fix an ordering of occurrence positions and use the breadth-first tree
rooted at none. For a fixed chosen tree, the contributing graphs form
the interval between the source's stem and token. The token permits
exactly the extra edges preserving breadth-first distances and
least-parent choices. Every subset of these extra edges is allowed.
The signed contribution of that interval is exactly

\[
(-1)^{|\operatorname{stem}|}
\sum_{g\subseteq\operatorname{token}\setminus\operatorname{stem}}
(-1)^{|g|}
=
(-1)^{|\operatorname{stem}|}
(1-1)^{|\operatorname{token}\setminus\operatorname{stem}|}.
\tag{19}
\]

Its absolute value is zero or one. The intervals partition the connected
graphs, so

\[
|\operatorname{coefficient}(R,z)|
\leq
\sum_p\mathbf1_{\operatorname{Graph.sprouts}
                       (\operatorname{pot}(R,z),p)}.
\tag{20}
\]

By (6), each graph tree is an overlap tree to which (17) applies.
Graph.allowed_range and ranges_allowed prove both interval inclusions;
Graph.interval proves cancellation; Graph.pay gives (20).
Taking the absolute value of each graph separately would destroy
this argument. [Graph][graph]

## 6. Root choice and the correct occurrence factorial

The source defines

\[
\operatorname{charge}(X,B,w,a,i)
=w(i)\operatorname{currency}(B,a,X i),
\]

\[
\operatorname{clusters}(R,w,z)=
\frac{|\operatorname{coefficient}(R,z)|}{(m+1)!}
\prod_{i\in\operatorname{Option}(\operatorname{Fin}m)}w(z i).
\tag{21}
\]

Its atVertex replaces the weight at one occurrence j by a root weight
u and divides by m!, not (m+1)!. Suppose

\[
u(i)\geq0,\qquad
\sum_i u(i)\operatorname{currency}(B,a+\delta,X i)\leq b.
\tag{22}
\]

For root none, (17), (20), and
currency(B,a,X i)currency(B,δ,X i)=currency(B,a+δ,X i)
give

\[
\sum_z\operatorname{atVertex}
(R,\operatorname{charge}(X,B,w,a),
   \operatorname{charge}(X,B,u,a),\mathrm{none},z)
\leq bq^m.
\tag{23}
\]

Relabelling by the swap of j and none preserves (18), giving (23) for
every root position j.

Let the source predicate Q mark permitted root labels, and let
u(i)=w(i) for marked labels and zero otherwise. If a tuple has a marked
occurrence, that root contributes exactly (m+1) times (21). Therefore

\[
\begin{aligned}
&\mathbf1_{\exists j:\,Q(zj)}
\operatorname{clusters}(R,\operatorname{charge}(X,B,w,a),z)\\
&\leq\frac1{m+1}\sum_j
\operatorname{atVertex}
(R,\operatorname{charge}(X,B,w,a),
   \operatorname{charge}(X,B,u,a),j,z).
\end{aligned}
\tag{24}
\]

There are exactly m+1 root positions. Their sum in (23) and the factor
in (24) cancel, leaving bq^m. Marking x∈X i permits b=γ by (5).

If the coefficient in (18) is nonzero, a connected graph and spanning
tree exist. Adding its intersecting supports successively gives

\[
\operatorname{coverNumber}(B,\operatorname{unionOf}(X,z))
\leq\sum_i\operatorname{coverNumber}(B,X(z i)).
\tag{25}
\]

For a≥0 this pays the whole-support exponential by the product of
individual exponentials in (24). A zero coefficient contributes zero.
The complete tail is therefore

\[
\sum_{k=m}^{\infty}\gamma q^k=\frac{\gamma q^m}{1-q},
\]

which proves (1) with all occurrence multiplicities.
[Clusters.budget_root; cluster_at; cluster_tail; connected_pay;
pay_cover; log_hit_tail][clusters]

## 7. The logarithm is the actual real logarithm of the gas

For real, possibly signed, amplitudes w, use |w| in (5). In this
section R is symmetric and reflexive, the source's Hard R. Every
support X i is then nonempty: apply Tests to R(i,i) to obtain a site
in X i intersected with itself. This is the hX argument of
Log.price_log, so no independent physical nonemptiness assumption is
added. Nonemptiness is required for the global sum over sites: the
per-site bound alone does not see empty-support labels.
The source's total and logSum are

\[
\begin{aligned}
\operatorname{total}(R,w)
&=\sum_{\substack{s\ \mathrm{finite}\\s\ \mathrm{compatible}}}
\prod_{i\in s}w(i),\\
\operatorname{logSum}(R,w)
&=\sum_{m=0}^{\infty}\frac1{(m+1)!}
\sum_{z:\operatorname{Option}(\operatorname{Fin}m)\to\iota}
\operatorname{coefficient}(R,z)\prod_iw(z i).
\end{aligned}
\tag{26}
\]

The empty set contributes one to total. There is no empty tuple in
logSum.

For a finite alphabet, gasRow R w n is the degree-n coefficient of
the gas with amplitudes tw. The source's logRow R w m is the
degree-(m+1) coefficient of the second series. Distinguish one
occurrence among m+1. Choose the k other occurrences in its connected
component in \(\binom mk\) ways. The complement carries arbitrary
graphs. Division by the exact factorials gives

\[
(m+1)\operatorname{gasRow}(R,w,m+1)
=
\sum_{k=0}^m(k+1)\operatorname{logRow}(R,w,k)
                 \operatorname{gasRow}(R,w,m-k).
\tag{27}
\]

This is the actual connected-component decomposition, with no
distinctness requirement on the label tuple.
[Partition.partition; Coef.discrete; Coef.recurrence][coef]

In FiniteLog.exact_polynomial the source's P(t) is the gas polynomial
and log(t) is
\(\sum_m\operatorname{logRow}(R,w,m)t^{m+1}\).
Summing the fixed-degree bound proved in Section 6 before its geometric
tail summation over the \((n.\mathrm{val})^4\) sites gives

\[
|\operatorname{logRow}(R,w,m)|\leq(n.\mathrm{val})^4\gamma q^m.
\tag{28}
\]

The positive quantity in (13) is at most q by Ready, so q>0.
The source chooses \(u=(1+q^{-1})/2\); then u>1 and
\(qu=(q+1)/2<1\). The derivative series on (−u,u) has the summable
majorant \((n.\mathrm{val})^4\gamma(m+1)(qu)^m\), since

\[
\sum_{m=0}^{\infty}(m+1)(qu)^m=(1-qu)^{-2}.
\]

Equation (27) gives \(P'(t)=\operatorname{log}'(t)P(t)\), so

\[
\frac{d}{dt}\bigl[P(t)e^{-\operatorname{log}(t)}\bigr]=0.
\]

At t=0 the bracket is one. At t=1,

\[
\operatorname{total}(R,w)
=e^{\operatorname{logSum}(R,w)}>0,\qquad
\log\operatorname{total}(R,w)=\operatorname{logSum}(R,w).
\tag{29}
\]

For an infinite alphabet, restrict to finite subsets D. Every fixed
tuple and finite compatible set is eventually included. The absolute
logarithm bound and

\[
\sum_s|\operatorname{value}(R,w,s)|\leq e^{(n.\mathrm{val})^4\gamma}
\]

justify dominated convergence, preserving (29).
Positivity is a conclusion, not an assumption used to open the
logarithm. The total logarithm is extensive; (1) is the volume
independent per-site estimate. [FiniteLog; Log.price_log][log]

For one repeated address, the gas is exactly 1+w. The coefficient on
m+1 occurrences is \((-1)^m m!\), so its term in (26) is
\((-1)^m w^{m+1}/(m+1)\). Omitting repeated addresses would retain
only the first term and violate the gas identity.

## 8. The compatibility change caused by a forced support

The source's cut X Y w sets w i to zero if X i meets Y.
Its missing X Y w z is the original signed logarithmic term when the
full tuple support meets Y, zero otherwise. Term by term,

\[
\operatorname{term}(R,\operatorname{cut}(X,Y,w),z)
=\operatorname{term}(R,w,z)-\operatorname{missing}(X,Y,w,z).
\tag{30}
\]

If no support meets Y all factors are unchanged; if one does its
cut factor is zero. Summing (1) over sites in Y gives

\[
\sum_{\substack{z\\z.1\geq m}}
|\operatorname{missing}(X,Y,w,z)|
\leq |Y|\frac{\gamma q^m}{1-q}.
\tag{31}
\]

For the standard blocked relation, (29)–(31) imply

\[
\begin{aligned}
&\operatorname{total}(R,\operatorname{cut}(X,Y,w))\\
&=\operatorname{total}(R,w)
  \exp\!\left[-\sum_z\operatorname{missing}(X,Y,w,z)\right],
\end{aligned}
\tag{32}
\]

\[
\begin{aligned}
\operatorname{total}(R,w)e^{-|Y|\gamma/(1-q)}
&\leq\operatorname{total}(R,\operatorname{cut}(X,Y,w))\\
&\leq\operatorname{total}(R,w)e^{|Y|\gamma/(1-q)}.
\end{aligned}
\tag{33}
\]

The original signs remain in (32). No independence of missing
clusters is inferred. [Absence.opens; missing_tail; restores_log][absence]

## 9. Reassemble every forced and missing-log multiplicity

The source's new alphabet is

\[
\operatorname{Atoms}(\kappa,\iota)
=\kappa\sqcup\operatorname{Clusters}(\iota).
\]

An atom in κ is a forced term with weight d and support Y.
A cluster atom has weight clusters R u and support unionOf X.
These are the source's grade and test.

The source's Reps is a finite set r.1 of distinct atom labels with
an integer r.2 i≥0 at every present label. The actual multiplicity
is r.2 i+1:

\[
\begin{aligned}
\operatorname{manyW}(w,r)
&=\prod_{i\in r.1}\frac{w(i)^{r.2(i)+1}}{(r.2(i)+1)!},\\
\operatorname{card}(r)&=\sum_{i\in r.1}(r.2(i)+1),\\
\operatorname{tally}(e,r)&=\sum_{i\in r.1}(r.2(i)+1)e(i).
\end{aligned}
\tag{34}
\]

For 0≤w(i)≤σ<1,

\[
\sum_{k=0}^{\infty}\frac{w(i)^{k+1}}{(k+1)!}
\leq\sum_{k=0}^{\infty}w(i)\sigma^k
=\frac{w(i)}{1-\sigma}.
\tag{35}
\]

Multiply these convergent nonnegative series for every distinct atom
in r.1. To sum the distinct connected sets, number a k-label set
in all k! ways. This exactly cancels the k! in (14); the resulting
numbered forests inject into the full family used in (17).
This is Distinct.touch_tail and Copies.paid.

The complete Omissions.restore hypotheses are:

| Input | Requirement |
|---|---|
| Unforced terms | u≥0; Ready X M u (A+δ′) γ δ q |
| Forced terms | d≥0; Hit Y M d (A+δ′) c |
| Geometry | Every support is nonempty; Tests R X |
| Support reserve | A≥0; δ′>0 |
| Multiplicity reserve | t≥1; 0≤σ<1 |
| Forced mark | μ≥0 |
| Combined budget | \(te^\mu c/(1-\sigma)+t\gamma/[(1-\sigma)(1-q)]\leq\eta\) |
| Second tree step | \(0<\eta\leq\sigma\); degreePrice M η δ′≤q′<1 |

Assign mark e(i)=μ to forced atoms and zero to missing-log atoms.
Enlarge each atom weight to

\[
\frac{t\,w(i)e^{e(i)}}{1-\sigma}.
\tag{36}
\]

The two Hit contributions are \(te^\mu c/(1-\sigma)\) and
\(t\gamma/[(1-\sigma)(1-q)]\), the latter by (1) with m=0.
Their sum is at most η. Thus the new weights satisfy Ready.

For completeness, its single-label Hit bound also guarantees the
hypothesis of (35): choose a site in the nonempty support of that
label. The inflated, support-weighted label is at most η≤σ.
Since the inflation includes \((1-\sigma)^{-1}\geq1\) and the
reserve exponential is at least one, the weight whose copies are
being summed is itself at most σ. No additional per-label smallness
assumption is silently added.

For a collection with at least one forced atom and at least m total
copies,

\[
\begin{aligned}
\operatorname{manyW}(twe^e,r)
&=t^{\operatorname{card}(r)}
  e^{\operatorname{tally}(e,r)}
  \operatorname{manyW}(w,r),\\
t^{\operatorname{card}(r)}&\geq t^m,\qquad
\operatorname{tally}(e,r)\geq\mu.
\end{aligned}
\tag{37}
\]

The connected-support currency is paid by the product of the atom
currencies using (25). Equations (17), (35)–(37) therefore give

\[
\boxed{
\begin{aligned}
&\sum_{\substack{r\ \mathrm{connected},\
x\in\bigcup_{i\in r.1}\operatorname{test}(i)\\
r\ \mathrm{contains\ a\ forced\ atom},\
\operatorname{card}(r)\geq m}}
e^{A\operatorname{coverNumber}
       (M,\bigcup_{i\in r.1}\operatorname{test}(i))}
\operatorname{manyW}(\operatorname{grade},r)\\
&\hspace{25mm}\leq
t^{-m}e^{-\mu}\frac{\eta}{1-q'}.
\end{aligned}}
\tag{38}
\]

All positive multiplicities are present. Physical eligibility or
exclusion conditions restrict this nonnegative majorant and remain
in the actual amplitudes. This estimate does not itself construct
their exact physical restoration identity.
[Distinct; Copies.estimates; Omissions.restore][omissions]

## 10. The literal pure-gauge input and the constant 40

The source's Cash H carries the actual physical invoices. Its
thinPay j and broadPay j majorize the complete unforced and forced
entries, including their \((1+H.\operatorname{shapeW})^j\) moments.
Threshold.coinPay and errorPaid state these amplitude comparisons.

For the same Target Q, the literal definitions are

\[
\begin{aligned}
Q.\operatorname{overture}(L,\mu,x,j)
&=Q.\operatorname{quantum}(L,\mu,x,0,j,0,0),\\
Q.\operatorname{mergeScale}(L,\mu,x,j)
&=20Q.\operatorname{overture}(L,\mu,x,j),\\
Q.\operatorname{quantum}(L,\mu,x,0,j,1,0)
&=Q.\operatorname{overture}(L,\mu,x,j)
  e^{-Q.\operatorname{mark}(L,\mu,x)}.
\end{aligned}
\tag{39}
\]

Cash.Renewed j a δ δ′ H contains precisely:

- a≥0;
- Ready H.smallAt (radiusB x) (H.thinPay j) (a+δ′)
  (Q.overture L μ x j) δ (1/2);
- Hit H.largeAt (radiusB x) (H.broadPay j) (a+δ′)
  (Q.quantum L μ x 0 j 1 0);
- degreePrice (radiusB x) (Q.mergeScale L μ x j) δ′≤1/2;
- Q.mergeScale L μ x j≤1/2;
- δ′>0 and a+δ′+δ≤Q.exp.

The first Ready also contains δ>0 and overture>0.
Cash.anew constructs this entire package for every actual Cash above
a single threshold fixed after the stated parameters. Its proof uses
Target.certify and H.goods/H.gross; it does not assume a new
per-input Ready witness. [Threshold; Fire.anew][fire]

Substitute in (38)

\[
t=2,\quad \sigma=q=q'=\frac12,\quad
\eta=Q.\operatorname{mergeScale}(L,\mu,x,j),
\]

with abstract forced mark equal to \(Q.\operatorname{mark}(L,\mu,x)\).
The combined-budget computation is exactly

\[
\begin{aligned}
&4e^{Q.\operatorname{mark}(L,\mu,x)}
 \left(Q.\operatorname{overture}(L,\mu,x,j)
 e^{-Q.\operatorname{mark}(L,\mu,x)}\right)
 +4\left(\frac{Q.\operatorname{overture}(L,\mu,x,j)}{1-1/2}\right)\\
&=4Q.\operatorname{overture}(L,\mu,x,j)
 +8Q.\operatorname{overture}(L,\mu,x,j)\\
&=12Q.\operatorname{overture}(L,\mu,x,j)
\leq20Q.\operatorname{overture}(L,\mu,x,j)
=Q.\operatorname{mergeScale}(L,\mu,x,j).
\end{aligned}
\tag{40}
\]

Its unused numerical margin is exactly
\(8Q.\operatorname{overture}(L,\mu,x,j)\).
The result is

\[
2^{-m}e^{-Q.\operatorname{mark}(L,\mu,x)}
\frac{20Q.\operatorname{overture}(L,\mu,x,j)}{1-1/2}
=
40\,2^{-m}e^{-Q.\operatorname{mark}(L,\mu,x)}
Q.\operatorname{overture}(L,\mu,x,j).
\tag{41}
\]

This is Bulkhead.stocks and the definition of armK, not a proposed
replacement constant. Bulkhead.bulkhead keeps the actual Fresh,
connectivity, support and copy-cut conditions in the physical
excels majorant, and bounds it by (41). [Bulkhead][bulkhead]

There are two different support reserves: δ for the logarithm and
δ′ for forced restoration. The incoming budget at a+δ′+δ pays the
outgoing exponent a. Neither reserve can be discarded.

## 11. The same estimate retains the physical source coefficients

The source-enriched implementation is Garden.field followed by
Dreams.lucent and Dreams.bright. Here B is the source's nonnegative
real source-budget parameter; the geometric radius is radiusB x.

The exact definitions from Daisy.Corral, Solvent and Rose are

\[
\begin{aligned}
\operatorname{sailUp}(Q,L,x)
&=\operatorname{betaF}(G,x,L)^{Q.\operatorname{rate}/2},\\
\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)
&=(1+2^{j+2}B)
\left[Q.\operatorname{overture}(L,\mu,x,k)
+2(\operatorname{swing}(Q,L,\mu,1,x,0)).
       \operatorname{ceiling}(0,k,0,0)\right],\\
\operatorname{pledgeX}(L,Q,\mu,x,k)
&=Q.\operatorname{overture}(L,\mu,x,k)
+2(\operatorname{swing}(Q,L,\mu,1,x,0)).
       \operatorname{ceiling}(0,0,0,0),\\
\operatorname{pledgeQ}(L,Q,\mu,x,B,j,k)
&=10[\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)
    +\operatorname{pledgeX}(L,Q,\mu,x,k)],\\
\operatorname{daisD}(Q,L,\mu,x,k)
&=\operatorname{pledgeX}(L,Q,\mu,x,k)
e^{-Q.\operatorname{mark}(L,\mu,x)}.
\end{aligned}
\tag{42}
\]

Bikes requires 0≤a, 0<e, a+2e≤Q.exp, positive betaF, the actual
Buy transport and radiusB(betaF G x L)≤2 radiusB x, together with

\[
\begin{gathered}
\operatorname{degreePrice}(\operatorname{radiusB}(x),
                          \operatorname{pledgeA}(L,Q,\mu,x,B,j,k),e)
\leq\operatorname{sailUp}(Q,L,x)\leq\frac12,\\
\operatorname{pledgeQ}(L,Q,\mu,x,B,j,k)\leq\frac12,\qquad
\operatorname{degreePrice}(\operatorname{radiusB}(x),
                          \operatorname{pledgeQ}(L,Q,\mu,x,B,j,k),e)
\leq\frac12.
\end{gathered}
\tag{43}
\]

With the same Cash and Plot, Garden.field supplies Ready for the full
unforced tune weights at exponent a+e with reserve e, budget pledgeA
and factor sailUp, plus the forced Hit budget daisD at exponent a+e.
For B≥0, that theorem also proves positivity of pledgeA, pledgeX
and pledgeQ from overture>0 and the nonnegative full activity budgets;
pledgeQ>0 is derived here, not an extra field of Bikes.
Equation (1) gives

\[
\operatorname{Hit}(\operatorname{bookFoot},\operatorname{radiusB}(x),
\operatorname{lace},a+e,
\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)/(1-\operatorname{sailUp}(Q,L,x))).
\tag{44}
\]

For forced restoration, the literal combined-budget calculation is

\[
\begin{aligned}
&4e^{Q.\operatorname{mark}(L,\mu,x)}
 (\operatorname{pledgeX}(L,Q,\mu,x,k)e^{-Q.\operatorname{mark}(L,\mu,x)})
+\frac{4\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)}
       {1-\operatorname{sailUp}(Q,L,x)}\\
&=4\operatorname{pledgeX}(L,Q,\mu,x,k)
+\frac{4\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)}
       {1-\operatorname{sailUp}(Q,L,x)}\\
&\leq4\operatorname{pledgeX}(L,Q,\mu,x,k)
 +8\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)\\
&\leq10[\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)
        +\operatorname{pledgeX}(L,Q,\mu,x,k)]
=\operatorname{pledgeQ}(L,Q,\mu,x,B,j,k).
\end{aligned}
\tag{45}
\]

The margin relative to the intermediate upper bound
\(4\operatorname{pledgeX}(L,Q,\mu,x,k)
 +8\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)\) is exactly
\(2\operatorname{pledgeA}(L,Q,\mu,x,B,j,k)
 +6\operatorname{pledgeX}(L,Q,\mu,x,k)\).
Relative to the original combined price, the exact margin is
\([10-4/(1-\operatorname{sailUp}(Q,L,x))]
 \operatorname{pledgeA}(L,Q,\mu,x,B,j,k)
 +6\operatorname{pledgeX}(L,Q,\mu,x,k)\), which is at least that value.
Equation (38) gives a copy-cut bound
\(2^{1-m}e^{-Q.\operatorname{mark}(L,\mu,x)}
 \operatorname{pledgeQ}(L,Q,\mu,x,B,j,k)\).
The actual Dreams.bright call uses m=0:

\[
\operatorname{Hit}(\operatorname{library},\operatorname{radiusB}(x),
\operatorname{bold},a,\,
2e^{-Q.\operatorname{mark}(L,\mu,x)}
\operatorname{pledgeQ}(L,Q,\mu,x,B,j,k)).
\tag{46}
\]

These bounds keep the full label grammar and its physical eligibility
tests. The source's Wreath.votes supplies Switch.Paid for every vote.
Paid means that every subset of the finite source family has a
nonnegative coefficient majorant, the total of those majorants is at
most the price, and there is a continuous coefficient model as the
real switching parameter tends to zero. Multiplication, powers and
sums preserve those bounds. Dreams.fair and fairs use the exact
factorials (21) and (34).

Thus (44) and (46) control source coefficients, not only the vacuum
value. They do not by themselves prove all spatial field-derivative
conditions of Activities.RegularFamily. [Garden; Dreams; Switch][dreams]

## 12. Physical suppliers, parameter order, and remaining obligations

The traced chain is:

| Declaration | Supplied input or conclusion |
|---|---|
| Target.issue | Invoices for every admitted physical Intake and Stamp, at the stated parameter order |
| Invoices.vapors | Same-configuration bounds for forced factors, logarithmic/path factors, packet factors and every finite catastrophe event |
| Cash.circulates | Retains those invoices, optional-label Sales budgets and joint warning-event estimates |
| Physical body integration and mixed_hit | Produces nonnegative molecule prices from the entire sector integral |
| Cash.goods, gross and Target.certify | Supplies the full Renewed package through Cash.anew |
| Bulkhead.stocks, bulkhead | Applies the exact all-multiplicity forced closure (41) |
| Garden.field; Dreams.lucent, bright | Extends the same combinatorics to the paid source coefficients |
| Labelled assembly and VerifiedReset.Return.records | Uses these and the remaining geometry/regularity estimates to obtain the next complete activity validity package |

Invoices.vapors includes, for every finite warning set v,

\[
Y.\operatorname{dice.real}
\bigl(Y.\operatorname{catastrophe}(o.\xi,I.\operatorname{beta},v)\bigr)
\leq E^{|v|},
\]

plus the same-configuration implication that nonzero detection at every
i∈v places the fluctuation in that exact event. Independent warning
events are not assumed. [Issue; Batch][issue]

IssuePlan.quotesTogether combines the actual Q.issue output with
Cash.circulates and Cash.anew. Planning.exists_floors and waits
collect common requirements before selecting the numerical calendar.
The local inequalities are not asserted for every arbitrary calendar.
[IssuePlan][issueplan]

The source's Rate statement has the exact meaning

\[
\operatorname{Rate}(G,L,a,w)
\Longleftrightarrow
\forall v>a\ \exists x_0\ \forall x\geq x_0:
|w(x)|\leq\operatorname{betaF}(G,x,L)^v.
\tag{47}
\]

The blocking length L is fixed before x₀; the lattice period is absent
from x₀. This statement does not assert the boundary-power estimate
with exponent a.

The target has \(-1/2<Q.\operatorname{rate}<0\).
The budget functions have Rate exponent Q.rate; the ball-volume factor
in degreePrice has Rate exponent zero. Hence their degreePrice still
has Rate exponent Q.rate. Since
\(Q.\operatorname{rate}<Q.\operatorname{rate}/2<0\), choosing the
strictly larger exponent Q.rate/2 in (47) pays sailUp. The negative
power and betaF→+∞ then pay the constants 1/2. Intersecting the
finite set of eventual requirements gives Target.certify for Renewed
and Corral.stables for Bikes. [Numerics; Corral][numerics]

The reconstructed conclusion is therefore precise: full per-site
majorants give a summable repeated connected logarithm, its exact
real gas identity, and complete forced restoration with all
multiplicities and explicit constants. Two support-exponent reserves
pay the two nonlinear reorganizations. Per-site constants are
independent of lattice period.

Still separate are:

1. The detailed analytic derivation of all physical invoice inputs
   from stationary geometry, covariances and the correlated warning
   estimates.
2. The later assembly of every field of Activities.Valid and the
   exact blocked evaluator, beyond the two absolute budgets.
3. Preservation along the selected history, ultraviolet and
   infinite-volume arguments, and the complete source-preserving
   compiler/endpoint replay.

An arbitrary one-step output is not thereby proved to lie in the next
coupling band; the source retains its history-selection argument.
The combinatorial closure also does not prove that a fermionic theory
supplies these same analytic hypotheses.

## Source registry

The accompanying source_registry.json records the exact file hashes and
declaration names inspected. The receipt is file-identity evidence,
not kernel verification. All links below use the pinned revision.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[activities]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Activities.lean
[animals]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Animals.lean
[weigh]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Weigh.lean
[parent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Parent.lean
[forest]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Forest.lean
[ursell]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Ursell.lean
[graph]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Graph.lean
[clusters]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Clusters.lean
[coef]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Coef.lean
[log]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Log.lean
[absence]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Absence.lean
[omissions]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Omissions.lean
[fire]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Fire.lean
[bulkhead]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Bulkhead.lean
[dreams]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Dreams.lean
[issue]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean
[issueplan]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/IssuePlan.lean
[numerics]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Numerics.lean

