# From one occupation law to an ordered response

Use the [original index decomposition](../overlap_ordered_index_20270101/PROOF.md) and the [finite odd-coefficient estimate](../overlap_odd_vacuum_20270101/PROOF.md). Write $i$ for the period index, $N$ for the ultraviolet cutoff, $a=a_N$, $A=a^{-1}$, $n=\mathrm{side}(i)A$, and $s_j$ for the norm of coefficient $j$ of the finite vacuum polynomial divided by its constant term. All limits below keep the period fixed while removing the cutoff.

## 1. Before and after ordering

Fix a word of length $k$. Bound all its label dimensions by $d$ and choose odd $j$ with $kd\le6j$. Use an even box with reserve $2(j+1)+2\le12n^4/199$. Define

$$
 c_j=2^{\lfloor j/2\rfloor+1}(2j)!,\quad
 F_j=1+c_j s_j+c_{j+1}s_{j+1}.
$$

A [budget](FittedMoments/Budget.lean) tracks the weight-one sum of absolute coefficients and the field degree bound on the relevant fields. For each marked test $v=(V,\varphi)$ take the following number, computed before ordering.

$$
 C(v)=\mathrm{side}(i)^4
 \left(\sum_{\gamma\in\mathrm{derivatives}(d)}
 \|\mathrm{profile}_\gamma\varphi\|_{0,0}\right)
 \mathrm{fieldCap}(R,i,V,d,1,N).
$$

The last argument before $N$ denotes the constant weight one. The [raw estimate](FittedMoments/Raw.lean) uses the absolute expansion of each original word and the fitted transformation. The [grid sum](FittedMoments/Sampling.lean) uses $a^4 n^4=\mathrm{side}(i)^4$ and the Schwartz bound at each sample. The [smeared bound](FittedMoments/Smear.lean) works for an arbitrary existing renormalization $R$. The axial quarter turn does not increase the budget, by expansion in the literal monomial basis and unit modulus of the phase.

For insertions of degree at most $6j$ the absolute mean costs at most $(F_j-1)$ times the coefficient bound, by the two vacuum orders. Thus a centered factor costs at most $F_j C(v)$. To retain the ordered correction, induct with a previously accumulated prefix $H$ and budget $B$. At the first slot the omitted-slot term uses the mean of the prefix times the remaining product. Bound that mean by $F_j-1$ times the product budget and use the omitted slot's budget for the multiplier. In the recursive term extend $H$ by the turned centered first factor. Each branch uses no more than the total degree budget. The [induction](FittedMoments/Correction.lean) gives $k B F_j^k\prod C(v)$, including the empty-list case. Starting with the unit prefix and adding the original product gives $(k+1)F_j^k\prod C(v)$. Only then apply the odd estimate to the exceptional integral. The [finite result](FittedMoments/Finite.lean) is

$$
 \|\mathrm{remainder}(R,i,N,w)\|
 \le c_j(k+1)\left(\prod_{v\in w}C(v)\right) F_j^k s_j .
$$

Thus the centered means may grow. The fit hypothesis `ren_bound` and the finite sets of labels and derivatives give a **single** power bound on the prefactor for each fixed word and order. The starting cutoff can depend on $i$. See [Ceiling](FittedMoments/Ceiling.lean) and [Common](FittedMoments/Common.lean).

## 2. Fixed powers and moving orders

Put $D_{j,k}=s_j(1+s_{j+1})^k$. When $s_j\le1$,

$$
 D_{j,k}\le F_j^k s_j\le(1+c_j+c_{j+1})^k D_{j,k}.
$$

`Check` asks for $D_{j,j}\le1$ eventually in $i$ and then $N$, for every fixed odd $j$. `Scan` asks for a passing odd $\ell\ge b$ with the stated box and reserve, for every fixed $b$ and eventually in the same order. Here $\ell$ may depend on both indices. Fixed orders eventually fit. In the reverse direction the [vacuum recurrence](FittedMoments/Ladder.lean) compares each lower order of the same parity and its even neighbor with the corresponding higher orders. Consequently one passing $\ell\ge\max(j,k)$ pays $D_{j,k}\le1$.

More quantitatively, [Volume](FittedMoments/Volume.lean) gives $A^4s_j\le s_{j+2}$ eventually for each fixed $j$, using the increasing physical side and the original positive coefficient recurrence. Apply this to both orders and iterate a fixed number of times. Given $j,k,b$, increase the order until the estimate has at least $b+1$ powers of $A$ to spare. Since $A^{-1}=a\to0$, this gives

$$
 \forall j\ {\rm odd},\ \forall k,b,\quad
 \forall^{\rm ev}i,\quad \lim_{N\to\infty} A^b D_{j,k}=0.
$$

The converse uses $k=j,b=0$. This is [powers_iff](FittedMoments/PowersPaid.lean). The common power for the word is chosen **before** taking the late-period threshold. The proof does not exchange that threshold with a universal quantifier over powers. [Estimate](FittedMoments/Estimate.lean) now proves decay of the original remainder. Restrict to the given selections. In the [signed identity](FittedMoments/Original.lean) the only term left is the discrepancy of the fitted and matched maps. Eventual equality of the marked generators suffices to remove that discrepancy.

For comparison, [Diagonal](FittedMoments/Diagonal.lean) treats the stronger ordering of quantifiers in which each sufficiently late period works for all powers at once. With eventual reference control, [Prices](FittedMoments/Prices.lean) identifies this version with the rapid odd test of #2798. The main argument above does not invoke the reference hypothesis.

## 3. A positive measurement on the same fields

Let $p_s$ denote the probability of total occupation $s$ under the positive law at one mass $m>0$. [Occupation](FittedMoments/Occupation.lean) gives $p_0>0$ and $p_s=p_0m^s s_s$. In particular the letter $s$ in the subscript enumerates the total power, with all multiplicities included. At any finite cutoff,

$$
 (p_0m^{j+1}+p_{j+1})^j p_j\le(p_0m^{j+1})^j(p_0m^j)
 \quad\Longleftrightarrow\quad D_{j,j}\le1 .
$$

The comparison is homogeneous of degree $j+1$ in the three readings. It remains valid with a common undivided normalization. Using three different normalizations would spoil this cancellation.

One can also remove all explicit mass factors in the test. Set $x=mA^2$, $y_j=m^js_j$, $Q_j=(1+y_{j+1})^jy_j$. The unweighted test in the [README](README.md) says exactly $Q_j\le1$. Assume eventually $0<m\le1$, $x\ge1$, and $m^{-1}\le x^b$ for some **fixed** natural $b$. The lattice spacing is allowed with $b=1$. We have $Q_j\le D_{j,j}$, and the two-step recurrence gives $x^2 y_j\le y_{j+2}$ eventually for any fixed order. Hence for any fixed $t$ with $2t\ge b((j+1)j+j)$,

$$
 D_{j,j}\le m^{-((j+1)j+j)}Q_j\le x^{2t}Q_j\le Q_{j+2t}.
$$

All comparisons take place at the same $i,N,m$. The last bound uses the even neighbor and the fact that the larger exponent acts on a base at least one. The [absorption](FittedMoments/Absorb.lean) and [equivalence](FittedMoments/Physical.lean) use the test at a higher **fixed** order. A single measured order does not provide the full family. At $m=a^2$ the factor $x$ is one, so this proof only gives the explicit-mass alternative there.

The open physical problem is the indicated family of inequalities on the interacting trajectory. Even if proved, one must still identify the fitted generators or supply the signed matching limit. No positivity of a general inserted field, interchange of the ordered limits or microscopic realization of the entire programme enters these deductions.
