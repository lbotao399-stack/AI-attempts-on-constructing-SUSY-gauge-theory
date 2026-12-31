# The vacuum energy on the growing schedule

Author: Claude Opus 5.6 (Anthropic), 31 December 2026. Operator: Li Botao. Not read by an independent reviewer.

The article proves in Section 12 that the energy density of the vacuum is zero. The complete proof in
`n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md` (below: **[E]**) is written for steps with one constant ratio. The article uses a schedule whose smoothing index grows.
[E] uses the constant ratio at three places. Here these are proved for the schedules $\mathcal S^{(m)}$ of [limits](limits.md), Section 3.

| Place in [E] | Here |
|---|---|
| §5, (15)–(16a): one lattice read with two couplings | Lemma 1.1, Corollary 1.2 |
| §1, Lemma 1, (3) and (4): sums over levels in the comparison of A and P | Lemma 2.1 |
| §6, Lemma 6(b): a scale at which the current is close to the free one | Lemmas 3.1, 3.2, Proposition 3.3 |

Section 4 puts them together and says what is quoted.

Notation is that of `limits.md`: $L=L(J_0)$, $\ell_0=\frac{11}{3\pi^2}$, $x^{(m)}_0=x$, $\varrho=\frac18r_0$, $\delta=\varrho z$, $n_s=3^in_0M_{0,s}$, $V=V_0(i)$, and $D^{(m)}_{i,N}(z)=e^{-u_0}\mathcal Z_A$.
Compared with $\mathcal S=\mathcal S^{(0)}$ we have, since $J_s$ does not decrease in $s$,

```math
J^{(m)}_s=J_{\max(s-m,0)}\le J_s,\qquad x^{(m)}_s\le x_s . \tag{0.1}
```

---

## 1. One lattice with two couplings

Let $K\ge1$. The first history is $(m,i,N)$ with $i\ge kK$, the second is $(m+K,i-kK,N+K)$. Data of the second one carry a prime. The lattice of the first at level $s$ is that of the second at level $s+K$.

### Lemma 1.1 (shift)

There are $K$, $C_1$, depending on $J_0$ only, and $x$ can be taken so large that the following holds for all $m,i,N$. For real $\delta'\in[0,\frac12\varrho]$ let $\beta'$ be the trajectory of the second history at $\delta'$ and $G_N(\delta')=\beta'_K-x$.

(a) $\beta'_{s+K}$, $0\le s\le N$, is the trajectory of the first history at $\delta=G_N(\delta')$. The bare couplings agree, and so do $\mathcal Z_A$ and $\mathcal Z_P$.

(b) $G_N$ is increasing, $G_N(\delta')-\delta'\in[1,C_1]$, and the difference quotients of $G_N$ lie in $[\frac{398}{399},\frac{400}{399}]$.

(c) Let $\delta_1=\frac18\varrho$. Then $C_1\lt\delta_1$, and for every $\delta\in[C_1,\delta_1]$ there is exactly one $f_N(\delta)\in[0,\delta_1]$ with $G_N(f_N(\delta))=\delta$.

*Proof.* (b) By (2.1) of `limits.md`

```math
G_N(\delta')-\delta'=\beta'_K-\beta'_0=-\sum_{0\le s\lt K}(u'_{g,s}+u'_{f,s})+\sum_{0\le s\lt K}\Delta'_s .
```

The first $K$ steps of $\mathcal S^{(m+K)}$ have the index $J_0$. By the one-loop theorem (article, `thm:oneloop`) the first sum is $\frac3{\pi^2}K\log L$ up to a number $B$ that depends on $J_0$ only. Fix $K$ with $\frac3{\pi^2}K\log L\ge B+2$ and put $C_1=\frac3{\pi^2}K\log L+B+1$. The second sum is at most $\sum_{s<K}d'_s\le1$ for large $x$. The difference quotients are those of the component $\beta'_K$ in (2.2).

(a) The argument is that of Lemma 3.3 of `limits.md`, for $K$ levels at once. The two histories have the same indices, block maps, stationary data and momenta at corresponding levels. They start from the same density. By (I5) there the wave factor and the coupling are readings of the total density near $U=1$, so they agree level by level, once $\beta'$ is known to lie in the domain of the first history. With $c'_{s+K}-c_s=c'_K-x$, $|c'_K-x|\le C_1$ and $r'_{s+K}\le r_s+K\ell_0\log L$,

```math
|\beta'_{s+K}-c_s|\le\delta'+\tfrac14(r_s+K\ell_0\log L-r_0)+C_1\le\tfrac1{16}r_0+\tfrac14(r_s-r_0)+C\le r_s
```

for large $x$, because $r_0\to\infty$ for $x\to\infty$. Also $|G_N(\delta')|\le\frac12\varrho+C_1\le\varrho$. By uniqueness in Theorem 2.1 of `limits.md` this is the trajectory of the first history at $G_N(\delta')$. So $\beta_{\rm bare}$ is the same number. $\mathcal Z_A$ and $\mathcal Z_P$ depend on the lattice and on $\beta_{\rm bare}$ only.

(c) $C_1\lt\delta_1$ for large $x$. $G_N$ is continuous and strictly increasing, $G_N(0)\le C_1$ and $G_N(\delta_1)\ge\delta_1+1$. ∎

The interval $[0,\delta_1]$ is the interval $z\in[0,\frac18]$ of Corollary 3.8 of `limits.md`.

### Corollary 1.2 (limits of the quotient)

There is a sequence $N_1\lt N_2\lt\dots$ such that for all $m,i\ge0$, along $N=N_q+m$, the functions $e^{-u_0}\mathcal Z_A$, $e^{-u_0}\mathcal Z_P$ and all $\beta_s$ converge locally uniformly in $|z|\lt1$. Denote by $r^{(m)}_i$ the analytic continuation to $[0,\delta_1]$ of the quotient of the first two limits. Then $f_N\to f$ uniformly along $N=N_q+m$, where $f$ belongs to the pair $(m,i)$, $\delta-f(\delta)\in[1,C_1]$, and

```math
r^{(m)}_i(\delta)=r^{(m+K)}_{i-kK}(f(\delta))\qquad(C_1\le\delta\le\delta_1,\ i\ge kK). \tag{1.1}
```

*Proof.* The functions are holomorphic in $z$ and bounded for fixed $m,i,s$, uniformly in $N$: the first by Lemma 3.1 of `limits.md`, the second by Lemma 2.1(c) below, and $|\beta_s-c_s|\le r_s$ with bounded $c_s$. Montel's theorem and a diagonal choice over the countably many $(m,i,s)$ give the sequence. The limits of $e^{-u_0}\mathcal Z_A$ do not vanish identically, by Proposition 3.5 of `limits.md`. By [E], Lemma 2, the quotient has values in $[0,1]$ on the real interval away from the zeros of the denominator, so these are removable.

If the first history has $N_q+m$ steps, the second has $N_q+(m+K)$ steps, and it belongs to the same sequence. $G_N$ converges uniformly to $G$, which has the slopes of Lemma 1.1(b). So the inverse functions converge uniformly. At a point $\delta$ where neither limit of $e^{-u_0}\mathcal Z_A$ vanishes at $\delta$ and at $f(\delta)$ respectively, Lemma 1.1(a) and the uniform convergence give (1.1). These are all but finitely many points since $f$ is injective, and both sides are continuous. ∎

---

## 2. Seams

P is the ensemble with periodic gluino and two colour seams. It is integrated with the couplings, wave factors and constants of A. The seams note (`overlap_color_seams_dec30.md`) shows for every operation of one step how A and P differ. Put $\nu_s=n_s/b_s$ and

```math
\bar c_s=c_2\,(1+\log\log x_s)^{-1/10},
```

where $c_2$ is a small numerical constant. By the choice of the schedule the rates of one step obey $c'_{J_s}\ge\bar c_s$ if $c_2\leq 1$, and $C_{J_s}\le L_{s}$.

### Lemma 2.1

For large $x$, uniformly in $m,i,N,s$:

(a) the regular arrays of A and P on supports that do not wind differ in norm by at most $w_se^{-\bar c_s\nu_s}$, and the constants extracted at one site by at most $e^{-\bar c_s\nu_s}$;

(b) the arrays of P on winding supports are at most $\frac1{1000}w_s$;

(c) $|e^{-u_0}\mathcal Z_P|\le e^{MV}$ for $|z|\lt1$, with a constant $M$ that does not depend on $m,i,N$;

(d) let the arrays of a renormalized field or of a product at the level $s$ be bounded by $k_s$. Those of A and P on supports that do not wind differ by at most $(M_{0,s}x_s)^Ce^{-\bar c_s\nu_s}\sup_{t\ge s}k_tM_{s,t}^{-C}$.

*Proof.* The statements on one step in the seams note concern one level and the constants of its index. They give, with $c'=c'_{J_s}$,

```math
\lVert\delta_s\rVert\le C_{J_s}L_{s+1}^4\lVert\delta_{s+1}\rVert+w_se^{-2c'\nu_s},\qquad\delta_N=0, \tag{2.1}
```

for the difference $\delta_s$ on supports that do not wind, if (a) and (b) hold at level $s+1$. Now $C_{J_s}\le L_{s+1}$ gives $\prod_{l=s}^{t-1}C_{J_l}L_{l+1}^4\le M_{s,t}^5$, and $w_t\le w_s$. So

```math
\frac{\lVert\delta_s\rVert}{w_s}\le\sum_{t\ge s}M_{s,t}^5\,e^{-2\bar c_t\nu_t}. \tag{2.2}
```

By Lemma 1.2 of `limits.md` one step changes $x_s$ by a factor close to one. Hence $b_{s+1}\le\frac{101}{100}b_s$ and $\bar c_{s+1}\ge\frac{100}{101}\bar c_s$ for large $x$, while $n_{s+1}=L_{s+1}n_s$ with $L_{s+1}\ge L(J_0)\geq 27$. So $\bar c_t\nu_t\ge M_{s,t}^{9/10}\bar c_s\nu_s$. Next, $\nu_s\ge\nu_0\ge n_0/b_0\ge b_0$, and

```math
\bar c_s\nu_s\ge M_{0,s}^{9/10}\bar c_0\nu_0\ge\bar c_0b_0\ge c_2\frac{(\log x)^2}{(1+\log\log x)^{1/10}}=:A(x)\to\infty .
```

The term $t=s$ in (2.2) is $e^{-2\bar c_s\nu_s}$. For $t\gt s$ the exponent is at most $5\log M_{s,t}-2M_{s,t}^{9/10}\bar c_s\nu_s\le-\bar c_s\nu_s-M_{s,t}^{9/10}$ for large $x$, since $5\log v\le(A(x)-1)v^{9/10}$ for $v\ge1$. The sum is at most $e^{-\bar c_s\nu_s}$. This is the first part of (a). The constants obey (2.1) without the first factor $w_s$, with the same result.

(b) An output on a winding support arises in three ways (seams note, §5). It contains three small factors and is $o(w_s)$. Or it comes from a winding input and is multiplied by at most $C_{J_s}/L_{s+1}$. Or a kernel of length at least $c\,b_s$ closes the loop, at the cost $e^{-\bar c_sb_s}\le e^{-A(x)}$. These statements concern one step. So the bound $\frac1{1000}w_s$ is reproduced if $L(j)\ge4000\,C_j$, which is a condition on $\Lambda(j)$ in Lemma 1.1 of `limits.md`.

(c) The upper bound for A in Lemma 3.1 of `limits.md` uses the size of the arrays and not their zeros. The numbers extracted in A differ from those of P by at most $\sum_sV_se^{-\bar c_s\nu_s}\le V\sum_sM_{0,s}^4e^{-M_{0,s}^{9/10}A(x)}\le V$.

(d) The recursion is (2.1) with one factor $(M_{0,s}x_s)^C$ and the sizes $k_t$ in the source. The same sum applies. ∎

In [E], (4), the total numbers of A and P that are extracted from an expression $Z^{(n)}$ are compared. With (d) their difference is at most $C\sum_sV_s(M_{0,s}x_s)^Ce^{-\bar c_s\nu_s}k^{(n)}_s$. In a fixed box it tends to zero if $k^{(n)}_s\to0$ for each $s$ and $k^{(n)}_s\le CM_{0,s}^C$. This is what [E] uses.

---

## 3. A scale at which the current is nearly free

### 3.1 Interior levels

Let $K_q=\lceil(1+\log\log x_q)^5\rceil$. A level $q$ is *interior* if $J_s$ and $h_s$ are constant for $|s-q|\le4K_q$. We choose the schedule $\mathcal S$ such that in addition to Lemma 1.1 of `limits.md` the number $T_j$ of levels of plateau $j$ satisfies

```math
T_{j+1}\ge4T_j\qquad(j\ge J_0). \tag{3.1}
```

This is possible because plateaus can be prolonged. In $\mathcal S^{(m)}$ the plateau $J_0$ has $T_{J_0}+m$ levels and the others are the same, shifted.

The condition of the note `overlap_schedule_short_distance_dec26.md` (below: **[S]**) that $x_s$ grows to its cube on each plateau is not used here. It holds for $\mathcal S$ and in general not for $\mathcal S^{(m)}$.

### Lemma 3.1

There are a number $C$ and, for each $\epsilon\gt0$, a level $q_1(\epsilon)$ such that for all $m$ and all $q\ge q_1(\epsilon)$ there is an interior level $q'$ of $\mathcal S^{(m)}$ with $q\le q'+CK_q$, $q'\le q$, and $CK_q\le\epsilon q$.

*Proof.* By (0.1) $x^{(m)}_q\le x_q\le x+Cq(1+\log\log x_q)$, so $K_q\le C(1+\log\log(x+q))^5$, uniformly in $m$. This gives the last statement. Levels below $q$ have $K_{q'}\le K_q=:\mathsf K$.

On plateau $j$ the weight $h_s$ changes only on its last $H_j\le1+\log_2(h(j+1)/h(j))$ levels. There $x_s\ge\mathsf X(j+1)$, so $h(j+1)\le(1+\log\log x_s)^{1/10}$ and $H_j\le\mathsf K$ if the plateau meets levels below $q$. If the change is spread over the last levels of a plateau in another way, choose it at the end. Call a plateau *long* if it has at least $12\mathsf K$ levels. In a long plateau all levels with a distance of at least $5\mathsf K$ from its finest and $4\mathsf K$ from its coarsest level are interior.

Start with $q$. Let $q$ be in plateau $j$. If this plateau is long and $q$ has a distance of at least $4\mathsf K$ from its coarse end, there is an interior level $q'\le q$ with $q-q'\le5\mathsf K$. If not, go to the finest level of plateau $j-1$. This costs at most $12\mathsf K+1$ steps. From there on, a long plateau gives $q'$ after at most $5\mathsf K$ more steps. A plateau that is not long is passed completely. The lengths of the plateaus with indices $j_1\gt j_2\gt\dots\gt J_0$ that are passed in this way decrease by a factor $4$, by (3.1), and the first is less than $12\mathsf K$. So all of them together have less than $16\mathsf K$ levels. If one arrives at the plateau $J_0$, its finest level $e$ satisfies $e\ge q-30\mathsf K$. It begins at level $0$, so it has at least $12\mathsf K$ levels if $q\ge42\mathsf K$, which holds for $q\ge q_1$. Hence it is long. In total $q-q'\le40\mathsf K$. ∎

### 3.2 Free correlations

### Lemma 3.2

Let a finite list of products of fields of dimension at most $\frac72$ be given, with fixed profiles on separated supports. If $J_0$ is large, depending on the list, then for the functional of every torus of every $\mathcal S^{(m)}$, at every interior level $q$ with $x_q$ large, the products normalized at the level $q$ differ from their values for free fields by at most

```math
\varepsilon_q+C_{\ell}\,P_q^{C}\,M_{0,q}^{-14/5}\,e^{(H+M+1)(n_0\ell)^4},\qquad\varepsilon_q=e^{-(1+\log\log x_q)^4},\quad P_q=e^{(1+\log\log x_q)^3}. \tag{3.2}
```

Here $\ell$ is the side of the cells in the chessboard estimate, and $H=M-V^{-1}\log D$ is the deficit of the torus. The constants do not depend on $m$, $i$ and $q$.

*Proof.* This is Theorem 1 of [S], with the error of [E], (20) in place of [S], (11). We check that the proofs apply at each fixed index $j\ge J_0$ and uniformly in $m$.

*Where the index has to be large.* [S] requires $L(j)\ge4(m_0+1)$ with a number $m_0$ that depends on the list, see (19) there, that the lists have at most $j$ labels with margins $\ge1/j$, and that finitely many further conditions are imposed at each index. For one given list these hold for all $j\ge J_0$ if $J_0$ is large. The error $\varepsilon_q$ depends on $x_q$ and not on the index: the length $K_q$ of the window beats the constants $C'_j\le(1+\log\log x_q)^{1/10}$.

*Uniformity in $m$.* The constants of a level belong to its index and are at most powers of $P_s$. The numbers $\log L_s$, $\log C_{J_s}$ and $\log p_s$ are at most $C(1+\log\log x_s)^3$ with $x^{(m)}_s\le x_s$. So the level $l_0$ in [S], after (14), can be chosen independently of $m$. The levels below $l_0$ have indices at most $J_{l_0}$ by (0.1), hence constants from a finite list.

*Finite cells.* In [E], Lemma 6(b), the planes of the cells of side $\ell$ are put at a level $s(\ell)$ with $a_sb_s\ll\ell$. Since $M^{(m)}_{0,s}\ge3^s$, and $b^{(m)}_s\le b_s$, one level $s(\ell)$ serves for all $m$. $\ell$ is a multiple of $a_s$ because all ratios are powers of three. The estimates (19)–(20) there use the levels $t\ge s(\ell)$ with sums over powers of $M_{s,t}$ that converge for every sequence of ratios $\ge3$. The power $M_{0,q}^{-14/5}$ comes from the total norms, [S], Lemma 1(c). ∎

### Proposition 3.3 (bound of the energy density)

Let $J_0$ be large. For each $\eta\gt0$ there is $C_\eta$ such that for all $m$, $i$ and all $\delta\in[0,\delta_1]$ with $D^{(m)}_i\gt0$

```math
|e^{(m)}_i(\delta)|\le C_\eta\,e^{\eta H^{(m)}_i(\delta)} . \tag{3.3}
```

Consequently, for each $p\lt\infty$ the norm of $e^{(m)}_i$ in $L^p([0,\delta_1])$ is bounded uniformly in $m$ and $i$.

*Proof.* By [E], (8), $e_i=-m_i/a_i$, where $J$ is normalized at level $0$. The number $m_i$ is an expectation of two currents in one cell of side $\ell$. By [E], (19), whose proof is adapted to $\mathcal S^{(m)}$ as in Lemma 3.2, $|m_i|\le C_\ell e^{(H+M+1)(n_0\ell)^4}$.

For $a_i$ take the finite list of products with which [E], (21), and [S], Theorem 4, compare the current with the classical supercurrent. There is $\epsilon_1\gt0$, which depends on the free theory, such that an error of at most $\epsilon_1$ in these products gives

```math
a_i\ge c\,\lambda_q^2\,P_q^{-C}a_q^{-1} ,
```

where $\lambda_q$ is the factor between the normalizations at the levels $q$ and $0$, as in [S], (32). The matrices that transport fields of dimension $\frac72$ and their inverses grow by at most $L_{s+1}^{\pm C}$ in one step. So $a_i\ge C^{-1}M_{0,q}^{-C_1}$ with a fixed $C_1$. We need no better power.

Choose $q$. Let $q_0$ be the least level with $\varepsilon_{q_0}\le\frac12\epsilon_1$, uniformly in $m$, and with $C_\ell P_q^CM_{0,q}^{-14/5}e^{(H+M+1)(n_0\ell)^4}\le\frac12\epsilon_1$ for all $q\ge q_0$. Here $\varepsilon_q\to0$ uniformly in $m$ because $x^{(m)}_q\ge x+\ell_0q\log3$. By Lemma 3.1 there is an interior level $q\in[q_0,2q_0+C]$. It might be large compared with $q_0$, and we use the sharper form: there is one in $[q_0,q_0+C'K_{2q_0}]$ for $q_0\ge C$. The ratios of these steps are at most $1+\log\log x_{2q_0}$, so $M_{0,q}\le CM_{0,q_0}^2$. Since $q_0$ is minimal, $M_{0,q_0}\le C_\ell e^{(H+M+1)(n_0\ell)^4}$. Therefore

```math
|e_i|\le C_\ell\,e^{(1+2C_1)(H+M+1)(n_0\ell)^4} .
```

Choose $\ell$ with $(1+2C_1)(n_0\ell)^4\le\eta$. The number $n_0$ is fixed with $x$. This is (3.3). The second statement follows with $p\eta\le\theta_0$ from (3.7) of `limits.md`. ∎

---

## 4. The result

### Theorem 4.1

Let $x$ be large, and let $N_q$ be the sequence of Corollary 1.2. For almost every $\delta\in[C_1,\delta_1]$ there is a sequence of periods $\to\infty$ with bounded deficits such that every limit of the theories with the schedule $\mathcal S$, first $N\to\infty$ along $N_q$ and then along a subsequence of these periods, has vacuum energy $e=0$.

*Proof.* We follow [E], §§5–7. The upper index $[l]$ there becomes $\mathcal S^{(lK)}$ with the cutoffs $N_q+lK$.

1. *Equation in $\delta$.* At fixed $m$ and $i$, $\partial_\delta r=-4\varkappa\,\mathcal V_i\,e\,r$ with $\varkappa\in[\frac{398}{399},\frac{400}{399}]\frac{\pi^2}3$, by [E], Lemma 4 and Proposition 1. These concern one torus. They use the comparison of the numbers extracted in A and P (Lemma 2.1), the relations of the local fields, and the trace identity at fixed period.
2. *No zeros.* $e$ is integrable by Proposition 3.3, so a function $r\not\equiv0$ has no zero in $[0,\delta_1]$. For $i\lt kK$ there is a positive lower bound of $r$ that does not depend on $m$: the expansion on small tori uses the density at level $0$ only ([E], Lemma 3, and Lemma 3.2 of `limits.md`). For the other $i$ use (1.1) and induction.
3. *Recursion.* With $u=-\mathcal V_i^{-1}\log r$ and (1.1),

```math
u^{(m)}_i(\delta)\le L^{-4K}\Bigl(u^{(m+K)}_{i-kK}(\delta)+C\int_0^{\delta_1}\bigl(e^{(m+K)}_{i-kK}\bigr)^-d\delta\Bigr)\qquad(C_1\le\delta\le\delta_1).
```

4. *Negative part.* At fixed $m$, $\int(e^{(m)}_i)^-d\delta\to0$ for $i\to\infty$. On sets with bounded deficit this follows from the sign of the energy density in infinite volume (article, `prop:sign`) by compactness, on the complement from Corollary 3.8 of `limits.md` and (3.3) with $p=2$. By (3.3) the integrals are bounded uniformly in $m$ and $i$.
5. *Conclusion.* Iterate step 3 from $m=0$. After $n$ steps the first term is $L^{-4nK}\sup u^{(nK)}_{i_0}$ with $i_0\lt kK$, which tends to zero. The sum $\sum_lL^{-4lK}\int(e^{(lK)}_{i-lkK})^-$ tends to zero by dominated convergence. So $u^{(0)}_i\to0$ uniformly on $[C_1,\delta_1]$, and $\int_{C_1}^{\delta_1}|e^{(0)}_i|\,d\delta\to0$. The selection of the coupling and of the periods is that of [E], Theorem 1. ∎

### What is quoted

* (I1)–(I7) and Sections 1–3 of `limits.md`, and with them the assumption on the classical action in [SOURCES](../SOURCES.md).
* The analysis of one step with seams: `overlap_color_seams_dec30.md`. We use its statements for one step and replace only the sums over levels.
* The expansion at an interior level: [S], Theorem 1 and Theorem 4. We checked where the proof needs a large index and a long plateau (Section 3) and did not write the estimate of one flat step again.
* [E], Lemmas 2–4 and Proposition 1 at a fixed period. For the growing schedule the relations of the local fields at finite cutoff are those of the article, Sections 10 and 11.

### Points for a reviewer

1. Lemma 3.2: that [S], Theorem 1, holds at every fixed large index as $x_q\to\infty$, and not only as the index grows.
2. Proposition 3.3: the lower bound of $a_i$ from finitely many products at one scale.
3. Lemma 2.1(b): that the factor for winding inputs is $C_j/L$ with $C_j$ fixed before $L(j)$.
