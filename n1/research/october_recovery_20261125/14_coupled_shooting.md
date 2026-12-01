# 14. Coupled shooting: $n$-parameter topological theorem and the two-parameter recipe $(\beta,\mu)$

Issue #85 (october-recovery). Role: author. Read-only on every source; no build tool was run on the October tree.

Paths: `S/` = `submissions/openai-20261028/submission/` of the October repository. Project refs (read with `git show <ref>:<path>`): `M` = `origin/codex/n1-milestone-map-20261124` (`8316bf4`), `F69` = `origin/work/69-critical-closure-20261125` (`666f5a0`); `cat` = `M:n1/milestones/catalog.md`; `col` = `M:n1/research/stage30_20261124/wilson/ward/compact_one_loop.md`; `cc` = `F69:n1/research/critical_closure_20261125/README.md`; `D13` = `13_wilson_interface.md` of this directory.

Tags: **PROVED** = proved in this text. **QUOTED** = standard theorem, reference given. **FORMAL** = October Lean statement at the cited lines (opened and read). **DERIVED** = this agent's reading of the cited proof text or arithmetic on a quoted formula. **PROJECT** = project packet at the cited lines (natural-language note, not a formal proof). **HYPOTHESIS** = assumed here, proved in no source.

Usage status of the October declarations cited in §4 (`S/verification/declaration-usage.tsv`): `Curve`, `Curve.mono`, `Lives`, `Recipe.Relays`, `Recipe.Starter`, `Recipe.Issues`, `band`, `narrow`, `limits`, `Drifting`, `gates`, `Competes`, `steps`, `successful`, `Recipe.races`, `trajectory`, `Response.continuous`, `Response.balance_solve`, `correct`, `advance`: used. `Extension.UV.trial`, `Extension.UV.bottom_gates`: outside.

## 0. Conventions

$\mathbb R^n$ with $|x|_\infty=\max_i|x^i|$, $|x|_2=(\sum_i(x^i)^2)^{1/2}$. For $\emptyset\ne A\subseteq\mathbb R^n$: $\operatorname{dist}(x,A)=\inf_{y\in A}|x-y|_\infty$.

$$|\operatorname{dist}(x,A)-\operatorname{dist}(x',A)|\le|x-x'|_\infty;\qquad A\ \text{closed}:\ \operatorname{dist}(x,A)=0\iff x\in A.\tag{0.1}$$

(First: $\operatorname{dist}(x,A)\le|x-x'|_\infty+|x'-y|_\infty$ for all $y\in A$, infimum over $y$, symmetry. Second: $y_m\in A$, $|x-y_m|_\infty\to0$, $A$ closed.)

Level index: $k=N$ finest, $k=0$ coarsest (`S/YM/RG/History.lean:201-203`).

## 1. Quoted theorems and three lemmas

**(B) Brouwer** [QUOTED]. $D^n=\lbrace y\in\mathbb R^n:|y|_2\le1\rbrace$. Every continuous $h:D^n\to D^n$ has a fixed point. (A. Hatcher, *Algebraic Topology*, Cambridge Univ. Press 2002, Corollary 2.15; J. Milnor, *Topology from the Differentiable Viewpoint*, §2.)

**(T) Tietze** [QUOTED]. $Y$ normal topological space, $A\subseteq Y$ closed, $f:A\to\mathbb R$ continuous. Then there is a continuous $\tilde f:Y\to\mathbb R$ with $\tilde f|_A=f$. (J. Munkres, *Topology*, 2nd ed., Theorem 35.1(b); every metrizable space is normal: Theorem 32.2.) For $A=\emptyset$ take $\tilde f=0$.

(B) and (T) are the only statements used without proof. Locators of (T) (Munkres 35.1, 32.2) and of the papers in Lemma 1.2 (Miranda, Boll. UMI (2) 3 (1940) 5–7; Kulpa, Amer. Math. Monthly 104 (1997) 545–550) were checked by the topology reviewer through secondary sources; the corollary number in Hatcher was not confirmed. For $n=1$, Lemma 1.2 is the intermediate value theorem and (B) is not needed.

**Lemma 1.1** (fixed points on a box) [PROVED from (B)]. $K=\prod_{i=1}^n[a^i,b^i]$, $a^i<b^i$. Every continuous $h:K\to K$ has a fixed point.

*Proof.* $\alpha:K\to[-1,1]^n$, $\alpha^i(x)=(2x^i-a^i-b^i)/(b^i-a^i)$: affine bijection.
$$\phi:[-1,1]^n\to D^n,\ \ \phi(0)=0,\ \ \phi(x)=\frac{|x|_\infty}{|x|_2}\,x;\qquad \psi:D^n\to[-1,1]^n,\ \ \psi(0)=0,\ \ \psi(y)=\frac{|y|_2}{|y|_\infty}\,y .$$
$|\phi(x)|_2=|x|_\infty\le1$, $|\psi(y)|_\infty=|y|_2\le1$: both map into the stated targets and are continuous at $0$; continuous elsewhere as quotients of continuous functions. For $x\ne0$, $\lambda=|x|_\infty/|x|_2$: $|\phi(x)|_2=|x|_\infty$, $|\phi(x)|_\infty=\lambda|x|_\infty$, $\psi(\phi(x))=\frac{|x|_\infty}{\lambda|x|_\infty}\lambda x=x$; symmetrically $\phi(\psi(y))=y$. Hence $\theta=\phi\circ\alpha:K\to D^n$ is a homeomorphism; (B) gives $y$ with $\theta h\theta^{-1}(y)=y$; $x=\theta^{-1}(y)$ satisfies $h(x)=x$. $\square$

**Lemma 1.2** (Poincaré–Miranda) [PROVED from Lemma 1.1]. $K=\prod_{i=1}^n[a^i,b^i]$, $a^i<b^i$; $f=(f^1,\dots,f^n):K\to\mathbb R^n$ continuous;
$$\forall i\ \forall x\in K:\qquad x^i=a^i\Rightarrow f^i(x)\le0,\qquad x^i=b^i\Rightarrow f^i(x)\ge0.\tag{1.1}$$
Then there is $x\in K$ with $f(x)=0$.

(Statement in this form: C. Miranda, Boll. Un. Mat. Ital. (2) 3 (1940) 5–7; W. Kulpa, Amer. Math. Monthly 104 (1997) 545–550.)

*Proof.* $r:\mathbb R^n\to K$, $r^i(y)=\min(\max(y^i,a^i),b^i)$; $T:K\to K$, $T(x)=r(x-f(x))$, continuous. Lemma 1.1: $T(x)=x$ for some $x\in K$. For each $i$:

- $x^i-f^i(x)<a^i$: $x^i=r^i(x-f(x))=a^i$, so $f^i(x)>x^i-a^i=0$ at a point with $x^i=a^i$; excluded by (1.1).
- $x^i-f^i(x)>b^i$: $x^i=b^i$, $f^i(x)<0$; excluded by (1.1).
- otherwise $x^i=x^i-f^i(x)$, i.e. $f^i(x)=0$. $\square$

Converse (not used): Lemma 1.2 $\Rightarrow$ every continuous $h:[-1,1]^n\to[-1,1]^n$ has a fixed point ($f=\mathrm{id}-h$ satisfies (1.1): $f^i=-1-h^i\le0$ on $x^i=-1$, $f^i=1-h^i\ge0$ on $x^i=1$); with the homeomorphism $\phi$ of Lemma 1.1 this is (B).

**Lemma 1.3** (pasting) [PROVED]. $Y$ topological space, $A_1,\dots,A_r\subseteq Y$ closed, $E=\bigcup_jA_j$, $u:E\to\mathbb R$ with $u|_{A_j}$ continuous for every $j$. Then $u$ is continuous on $E$.

*Proof.* $C\subseteq\mathbb R$ closed: $u^{-1}(C)=\bigcup_j(u|_{A_j})^{-1}(C)$, each term closed in $A_j$, hence in $Y$. $\square$

## 2. Theorem S ($n$-parameter shooting)

**Data.** $n\ge1$, $N\ge1$. Reals $a_k^i,b_k^i$ ($0\le k\le N$, $1\le i\le n$),
$$a_k^i<b_k^i\ \ (1\le k\le N),\qquad a_0^i\le b_0^i,\qquad W_k=\prod_{i=1}^n[a_k^i,b_k^i].$$
$X_N:=W_N$, $c_N:=\mathrm{id}_{W_N}$. For $k=N-1,\dots,0$, recursively: a continuous map $c_k:X_{k+1}\to\mathbb R^n$ and
$$X_k:=\lbrace x\in X_{k+1}:\ c_k(x)\in W_k\rbrace .$$

**Gates.** For all $k\in\lbrace0,\dots,N-1\rbrace$, $x\in X_{k+1}$, $i\in\lbrace1,\dots,n\rbrace$:
$$c_{k+1}^i(x)=a_{k+1}^i\ \Rightarrow\ c_k^i(x)<a_k^i,\qquad c_{k+1}^i(x)=b_{k+1}^i\ \Rightarrow\ c_k^i(x)>b_k^i.\tag{2.1}$$

**Theorem S** [PROVED]. For every $p\in W_0$ there is $x\in X_1$ with $c_0(x)=p$.

*Proof.*

**Step 1 (domains).** $X_N=W_N$ is compact; $X_k=X_{k+1}\cap c_k^{-1}(W_k)$ is closed in $X_{k+1}$ ($c_k$ continuous on $X_{k+1}$, $W_k$ closed). Hence $W_N=X_N\supseteq X_{N-1}\supseteq\dots\supseteq X_0$, all compact, and
$$x\in X_{k+1},\ 0\le k\le N-1\ \Longrightarrow\ c_{k+1}(x)\ \text{is defined and}\ c_{k+1}(x)\in W_{k+1}\tag{2.2}$$
($k+1=N$: $c_N(x)=x\in W_N$; $k+1<N$: $X_{k+1}\subseteq X_{k+2}=\operatorname{dom}c_{k+1}$ and the definition of $X_{k+1}$). Put $X_{N+1}:=W_N$.

**Step 2 (Lemma E, one coordinate, one level).** Let $0\le k\le N-1$, $1\le i\le n$, and $\gamma:W_N\to\mathbb R$ continuous with $\gamma=c_{k+1}^i$ on $X_{k+1}$. Then there is a continuous $u:W_N\to\mathbb R$ with

- (a) $u=c_k^i$ on $X_{k+1}$;
- (b) $x\in W_N$, $\gamma(x)\le a_{k+1}^i$ $\Rightarrow$ $u(x)<a_k^i$;
- (c) $x\in W_N$, $\gamma(x)\ge b_{k+1}^i$ $\Rightarrow$ $u(x)>b_k^i$.

*Proof of Lemma E.* $P^-:=\lbrace x\in W_N:\gamma(x)\le a_{k+1}^i\rbrace$, $P^+:=\lbrace x\in W_N:\gamma(x)\ge b_{k+1}^i\rbrace$: closed; $P^-\cap P^+=\emptyset$ because $a_{k+1}^i<b_{k+1}^i$ ($k+1\ge1$).

For $x\in X_{k+1}\cap P^-$: by (2.2) $a_{k+1}^i\le c_{k+1}^i(x)=\gamma(x)\le a_{k+1}^i$, so $c_{k+1}^i(x)=a_{k+1}^i$ and by (2.1)
$$c_k^i(x)<a_k^i\quad(x\in X_{k+1}\cap P^-);\qquad\text{likewise}\quad c_k^i(x)>b_k^i\quad(x\in X_{k+1}\cap P^+).\tag{2.3}$$

$\tilde u:W_N\to\mathbb R$: an extension of $c_k^i$ from the closed set $X_{k+1}$ by (T) ($\tilde u=0$ if $X_{k+1}=\emptyset$).

```math
d^\pm(x):=\begin{cases}\operatorname{dist}(x,X_{k+1}\cap P^\pm)&\text{if }X_{k+1}\cap P^\pm\ne\emptyset,\\ 1&\text{if }X_{k+1}\cap P^\pm=\emptyset,\end{cases}\qquad d^\pm\ge0\ \text{continuous on }W_N\ \text{by (0.1)}.
```

On the closed set $E:=X_{k+1}\cup P^-\cup P^+$ define

```math
u(x):=\begin{cases}c_k^i(x),&x\in X_{k+1},\\ \min\big(\tilde u(x),\,a_k^i-d^-(x)\big),&x\in P^-,\\ \max\big(\tilde u(x),\,b_k^i+d^+(x)\big),&x\in P^+.\end{cases}\tag{2.4}
```

- Well defined: $P^-\cap P^+=\emptyset$. For $x\in X_{k+1}\cap P^-$: $d^-(x)=0$ and $\tilde u(x)=c_k^i(x)<a_k^i$ by (2.3), so $\min(\tilde u(x),a_k^i)=c_k^i(x)$. For $x\in X_{k+1}\cap P^+$: $d^+(x)=0$, $\tilde u(x)=c_k^i(x)>b_k^i$, $\max(\tilde u(x),b_k^i)=c_k^i(x)$.
- Continuous on $E$: each of the three formulas is continuous on its closed set; Lemma 1.3.
- (b) for $x\in P^-$: if $d^-(x)>0$ then $u(x)\le a_k^i-d^-(x)<a_k^i$; if $d^-(x)=0$ then $X_{k+1}\cap P^-\ne\emptyset$ (otherwise $d^-=1$) and $x\in X_{k+1}\cap P^-$ by (0.1), so $u(x)=c_k^i(x)<a_k^i$ by (2.3).
- (c) for $x\in P^+$: symmetric.
- (a): first line of (2.4).

Extend $u$ from $E$ to $W_N$ by (T) ($W_N$ metric, hence normal). (a), (b), (c) involve points of $E$ only. $\square$

**Step 3 (global maps).** There are maps $g_k:W_N\to\mathbb R^n$, $k=N,\dots,0$, with

- (G1) $g_k$ continuous;
- (G2) $g_k=c_k$ on $X_{k+1}$;
- (G3) for $k\le N-1$, all $x\in W_N$, all $i$: $\ g_{k+1}^i(x)\le a_{k+1}^i\Rightarrow g_k^i(x)<a_k^i$, $\ \ g_{k+1}^i(x)\ge b_{k+1}^i\Rightarrow g_k^i(x)>b_k^i$.

$g_N:=\mathrm{id}_{W_N}$ ((G2): $c_N=\mathrm{id}$ on $X_{N+1}=W_N$). Given $g_{k+1}$ with (G1), (G2): $X_{k+1}\subseteq X_{k+2}$, so $g_{k+1}^i=c_{k+1}^i$ on $X_{k+1}$; Lemma E with $\gamma=g_{k+1}^i$ gives $g_k^i:=u$ for each $i$; (a), (b), (c) are (G2), (G3).

**Step 4.** For $1\le k\le N$:
$$X_k=\lbrace x\in W_N:\ g_j(x)\in W_j\ \text{for all}\ j\in\lbrace k,\dots,N\rbrace\rbrace .\tag{2.5}$$
$k=N$: $g_N=\mathrm{id}$, $X_N=W_N$. $k+1\to k$ ($1\le k\le N-1$): $X_k=\lbrace x\in X_{k+1}:c_k(x)\in W_k\rbrace=\lbrace x\in X_{k+1}:g_k(x)\in W_k\rbrace$ by (G2).

**Step 5 (faces of $W_N$).** Let $x\in W_N$, $x^i=a_N^i$. Then $g_N^i(x)=a_N^i\le a_N^i$; (G3) for $k=N-1,N-2,\dots,0$ in turn (each conclusion "$<$" implies the next premise "$\le$"):
$$x^i=a_N^i\ \Rightarrow\ g_0^i(x)<a_0^i;\qquad x^i=b_N^i\ \Rightarrow\ g_0^i(x)>b_0^i.\tag{2.6}$$

**Step 6 (zero).** $p\in W_0$, $f:=g_0-p$ on $W_N$ ($a_N^i<b_N^i$ since $N\ge1$). By (2.6): $x^i=a_N^i\Rightarrow f^i(x)<a_0^i-p^i\le0$; $x^i=b_N^i\Rightarrow f^i(x)>b_0^i-p^i\ge0$. Lemma 1.2: there is $x_\ast\in W_N$ with $g_0(x_\ast)=p$.

**Step 7 ($x_\ast\in X_1$).** Suppose $g_j^i(x_\ast)<a_j^i$ for some $j\in\lbrace1,\dots,N\rbrace$ and some $i$. (G3) for $k=j-1,\dots,0$ gives $g_0^i(x_\ast)<a_0^i\le p^i$, contradicting $g_0(x_\ast)=p$. Likewise $g_j^i(x_\ast)>b_j^i$ is impossible. Hence $g_j(x_\ast)\in W_j$ for all $j\in\lbrace1,\dots,N\rbrace$, and (2.5) with $k=1$ gives $x_\ast\in X_1$.

**Step 8.** (G2) with $k=0$: $c_0(x_\ast)=g_0(x_\ast)=p$. $\square$

**Remark 2.1** ($a_0^i=b_0^i$). Allowed. $W_0$ enters only Steps 6–7, through $a_0^i\le p^i\le b_0^i$; the sets $P^\pm$ of Lemma E are formed at levels $k+1\ge1$ only.

**Remark 2.2** (strictness).

(i) $a_k^i<b_k^i$ for $1\le k\le N$ is used once: $P^-\cap P^+=\emptyset$ in Lemma E. It is implied by the remaining hypotheses [PROVED]: assume the data and (2.1) with only $a_k^i\le b_k^i$ for all $k$, and let $m\ge1$ be the largest level with $a_m^i=b_m^i$ for some $i$. There is $x\in X_m$ (for $m=N$: $X_N=W_N\ne\emptyset$; for $m<N$: Theorem S for the levels $m,\dots,N$, level $m$ in the role of level $0$, whose windows at levels $>m$ are nondegenerate). By (2.2), $c_m^i(x)=a_m^i=b_m^i$; (2.1) at $k=m-1$ gives $c_{m-1}^i(x)<a_{m-1}^i\le b_{m-1}^i<c_{m-1}^i(x)$: contradiction.

(ii) The strict signs in (2.1) are used in Lemma E (b), (c) at points with $d^\pm(x)=0$ and, through (G3), in Steps 5 and 7. They are not necessary [PROVED]: let (2.1) be replaced by
$$c_{k+1}^i(x)=a_{k+1}^i\Rightarrow c_k^i(x)\le a_k^i,\qquad c_{k+1}^i(x)=b_{k+1}^i\Rightarrow c_k^i(x)\ge b_k^i,\tag{2.1'}$$
with $a_k^i<b_k^i$ for $1\le k\le N$ kept. Then the conclusion of Theorem S holds. Proof: (2.3) becomes $c_k^i\le a_k^i$ on $X_{k+1}\cap P^-$, $c_k^i\ge b_k^i$ on $X_{k+1}\cap P^+$; the same $u$ (2.4) is well defined and continuous and satisfies (a) and

- (b') $\gamma(x)\le a_{k+1}^i\Rightarrow u(x)\le a_k^i$, and $u(x)<a_k^i$ if moreover $x\notin X_{k+1}$ (then $d^-(x)>0$);
- (c') $\gamma(x)\ge b_{k+1}^i\Rightarrow u(x)\ge b_k^i$, and $u(x)>b_k^i$ if moreover $x\notin X_{k+1}$.

(G3') := (b'), (c') for $g_k$. Step 5: $g_0^i\le a_0^i$ on $x^i=a_N^i$, $g_0^i\ge b_0^i$ on $x^i=b_N^i$; Lemma 1.2 applies. Step 7: if $x_\ast\notin X_1$, by (2.5) there is $j\ge1$ with $g_j(x_\ast)\notin W_j$, say $g_j^i(x_\ast)<a_j^i$; by (2.5) $x_\ast\notin X_j$, hence $x_\ast\notin X_{k+1}$ for all $k<j$; (G3') for $k=j-1,\dots,0$ gives $g_k^i(x_\ast)<a_k^i$ each time, so $g_0^i(x_\ast)<a_0^i\le p^i$: contradiction.

October: `gates` proves the strict form (`S/YM/Shoot/Reach.lean:81-82`); `steps` uses it through `hy.le`, `hY.le` (`Reach.lean:136`); `bottom_gates` has the non-strict form (`S/YM/Extension/UV/Shoot.lean:25`).

**Remark 2.3** (intermediate levels) [PROVED]. For $0\le m\le N-1$ and $p\in W_m$ there is $x\in X_{m+1}$ with $c_m(x)=p$ (Theorem S for the levels $m,\dots,N$). Hence
$$c_m(X_m)=W_m\quad(0\le m\le N),\qquad X_m\ne\emptyset .$$

**Remark 2.4** (empty sets inside the construction). The cases $X_{k+1}=\emptyset$ and $X_{k+1}\cap P^\pm=\emptyset$ are covered by the conventions $\tilde u=0$, $d^\pm=1$ in Lemma E; by Remark 2.3 the first does not occur.

**Remark 2.5** (comparison with the sketch supplied with the task). The sketch defines, on $P^-$, $u=\min(\tilde u,a_k^i-\varepsilon^-)$ with $\varepsilon^-=\max\big(a_k^i-\tilde u,\operatorname{dist}(\cdot,X_{k+1}\cap P^-)\big)$. Since $a_k^i-\max(a_k^i-\tilde u,d)=\min(\tilde u,a_k^i-d)$, this is the second line of (2.4). The sketch leaves $\operatorname{dist}(\cdot,\emptyset)$ undefined; (2.4) uses $d^\pm=1$ in that case. The identity $X_{k+1}=\bigcap_{j\ge k+1}g_j^{-1}(W_j)$ of the sketch is (2.5). All other steps of the sketch are Steps 3, 5, 6, 7.

**Remark 2.6.** No uniqueness of $x$, no continuity of $x$ in $p$, and no structure of $X_k$ beyond compactness and Remark 2.3 are asserted. Only the scalar maps $c_k$ are extended (to $g_k$); Step 7 returns a point of $X_1$, where every $c_k$ is the given map.

## 3. Corollary S2 (two-parameter recipe)

### 3.1 Data and hypotheses

$N\ge1$. For $0\le k\le N$: a set $R_k$; functions $\beta_k,\mu_k:R_k\to\mathbb R$; a predicate $\mathrm{Lives}_k$ on $R_k$. For $0\le k\le N-1$: a relation $\mathrm{Relays}_k\subseteq R_k\times R_{k+1}$. A predicate $\mathrm{Starter}$ on $R_N$. For $0\le k\le N$, compact $X\subset\mathbb R^2$, $T:X\to R_k$: a property $\mathrm{Surface}_k(T,X)$ such that

- (S-i) $\mathrm{Surface}_k(T,X)$ $\Rightarrow$ $\beta_k\circ T$ and $\mu_k\circ T$ are continuous on $X$;
- (S-ii) $\mathrm{Surface}_k(T,X)$, $X'\subseteq X$ compact $\Rightarrow$ $\mathrm{Surface}_k(T|_{X'},X')$.

Numbers: $s>0$; $L_k>1$, $l_k=\log L_k>0$ ($0\le k\le N-1$); $t_k=\sum_{j<k}l_j$; $\bar\beta>0$;
$$\mathrm{floor}_k=\bar\beta+\tfrac s2\,t_k,\qquad\mathrm{ceil}_k=\bar\beta+2s\,t_k,\qquad 0\le\delta_{k+1}\le\tfrac s4\,l_k,\qquad\rho_0=0<\rho_k\ (1\le k\le N),$$
$$W_k:=[\mathrm{floor}_k,\mathrm{ceil}_k]\times[-\rho_k,\rho_k]\subset\mathbb R^2 .$$

Hypotheses ($u\in R_k$, $v\in R_{k+1}$, $0\le k\le N-1$):

- **(H1) coupling relay.** $\mathrm{Relays}_k(u,v)\Rightarrow|\beta_{k+1}(v)-\beta_k(u)-s\,l_k|\le\delta_{k+1}$.
- **(H2) mass gate.** $\mathrm{Relays}_k(u,v)$ and $\mu_{k+1}(v)=\rho_{k+1}$ $\Rightarrow$ $\mu_k(u)>\rho_k$; $\ \mathrm{Relays}_k(u,v)$ and $\mu_{k+1}(v)=-\rho_{k+1}$ $\Rightarrow$ $\mu_k(u)<-\rho_k$.
- **(H3) initial.** A map $F:W_N\to R_N$ with $\mathrm{Surface}_N(F,W_N)$ and, for all $(b,m)\in W_N$: $\beta_N(F(b,m))=b$, $\mu_N(F(b,m))=m$, $\mathrm{Lives}_N(F(b,m))$, $\mathrm{Starter}(F(b,m))$.
- **(H4) advances.** For every $k\le N-1$, every nonempty compact $X\subset\mathbb R^2$ and every $Q:X\to R_{k+1}$ with $\mathrm{Surface}_{k+1}(Q,X)$ and, for all $x\in X$, $\mathrm{Lives}_{k+1}(Qx)$, $\beta_{k+1}(Qx)\in[\mathrm{floor}_{k+1},\mathrm{ceil}_{k+1}]$, $|\mu_{k+1}(Qx)|\le\rho_{k+1}$: there is $T:X\to R_k$ with $\mathrm{Surface}_k(T,X)$ and, for all $x\in X$, $\mathrm{Lives}_k(Tx)$ and $\mathrm{Relays}_k(Tx,Qx)$.

### 3.2 Statement and proof

**Corollary S2** [PROVED from (S-i), (S-ii), (H1)–(H4); these are HYPOTHESES, §5]. There are $\tau_k\in R_k$, $0\le k\le N$, with

- (C1) $\mathrm{Starter}(\tau_N)$;
- (C2) $\mathrm{Lives}_k(\tau_k)$, $0\le k\le N$;
- (C3) $\mathrm{Relays}_k(\tau_k,\tau_{k+1})$, $0\le k\le N-1$;
- (C4) $\beta_k(\tau_k)\in[\mathrm{floor}_k,\mathrm{ceil}_k]$ and $|\mu_k(\tau_k)|\le\rho_k$, $0\le k\le N$; in particular $\beta_0(\tau_0)=\bar\beta$, $\mu_0(\tau_0)=0$;
- (C5) $|\beta_k(\tau_k)-\bar\beta-s\,t_k|\le\sum_{j<k}\delta_{j+1}$, $0\le k\le N$;
- (C6) $\tau_N=F(b_\ast,m_\ast)$ with $(b_\ast,m_\ast)=(\beta_N(\tau_N),\mu_N(\tau_N))\in W_N$; in particular $|\mu_N(\tau_N)|\le\rho_N$.

*Proof.*

**1 (windows).** $t_0=0$: $W_0=\lbrace(\bar\beta,0)\rbrace$. For $k\ge1$: $t_k>0$, $\mathrm{ceil}_k-\mathrm{floor}_k=\tfrac{3s}2t_k>0$, $\rho_k>0$. Data of Theorem S: $n=2$, $(a_k^1,b_k^1)=(\mathrm{floor}_k,\mathrm{ceil}_k)$, $(a_k^2,b_k^2)=(-\rho_k,\rho_k)$.

**2 (maps).** $X_N:=W_N$, $T_N:=F$, $c_N:=(\beta_N\circ F,\mu_N\circ F)=\mathrm{id}_{W_N}$ by (H3). Invariant for $1\le j\le N$:
$$(\mathrm I_j):\quad X_j\subseteq W_N\ \text{compact};\ \ \mathrm{Surface}_j(T_j|_{X_j},X_j)\ \text{if}\ X_j\ne\emptyset;\ \ \forall x\in X_j:\ \mathrm{Lives}_j(T_jx),\ c_j(x)\in W_j .$$
$(\mathrm I_N)$: (H3) and $c_N(x)=x\in W_N$. Given $(\mathrm I_{k+1})$, $0\le k\le N-1$: if $X_{k+1}\ne\emptyset$, (H4) with $X=X_{k+1}$, $Q=T_{k+1}|_{X_{k+1}}$ gives $T_k:X_{k+1}\to R_k$ with
$$\mathrm{Surface}_k(T_k,X_{k+1});\qquad\forall x\in X_{k+1}:\ \mathrm{Lives}_k(T_kx),\ \ \mathrm{Relays}_k(T_kx,T_{k+1}x);\tag{3.1}$$
if $X_{k+1}=\emptyset$, $T_k$ is the empty map. Put
$$c_k:=(\beta_k\circ T_k,\ \mu_k\circ T_k):X_{k+1}\to\mathbb R^2\ \ (\text{continuous by (S-i)}),\qquad X_k:=\lbrace x\in X_{k+1}:c_k(x)\in W_k\rbrace .\tag{3.2}$$
$X_k$ is compact; for $k\ge1$, $(\mathrm I_k)$ holds by (S-ii), (3.1), (3.2). The maps $c_k$ and sets $X_k$ are data of Theorem S.

**3 (gates (2.1)).** Let $x\in X_{k+1}$, $u=T_kx$, $v=T_{k+1}x$; $\mathrm{Relays}_k(u,v)$ by (3.1); $c_{k+1}(x)=(\beta_{k+1}(v),\mu_{k+1}(v))$, $c_k(x)=(\beta_k(u),\mu_k(u))$. With (H1), $t_{k+1}=t_k+l_k$, $\delta_{k+1}\le\tfrac s4l_k$, $s\,l_k>0$:
$$\beta_{k+1}(v)=\mathrm{floor}_{k+1}\ \Rightarrow\ \beta_k(u)\le\beta_{k+1}(v)-s\,l_k+\delta_{k+1}\le\bar\beta+\tfrac s2(t_k+l_k)-s\,l_k+\tfrac s4l_k=\mathrm{floor}_k-\tfrac s4l_k<\mathrm{floor}_k,\tag{3.4}$$
$$\beta_{k+1}(v)=\mathrm{ceil}_{k+1}\ \Rightarrow\ \beta_k(u)\ge\beta_{k+1}(v)-s\,l_k-\delta_{k+1}\ge\bar\beta+2s(t_k+l_k)-s\,l_k-\tfrac s4l_k=\mathrm{ceil}_k+\tfrac{3s}4l_k>\mathrm{ceil}_k.\tag{3.5}$$
Second coordinate: (H2).

**4 (shooting).** Theorem S with $p=(\bar\beta,0)$: there is $x_\ast\in X_1$ with $c_0(x_\ast)=(\bar\beta,0)$. Put $\tau_k:=T_k(x_\ast)$, $0\le k\le N$ ($x_\ast\in X_1\subseteq X_{k+1}=\operatorname{dom}T_k$ for $k\le N-1$, $x_\ast\in X_N=\operatorname{dom}T_N$).

- (C1), (C2) for $k=N$, (C6): (H3), $\tau_N=F(x_\ast)$, $c_N(x_\ast)=x_\ast\in W_N$.
- (C2) for $k<N$, (C3): (3.1) at $x_\ast\in X_{k+1}$.
- (C4): $k=0$: $c_0(x_\ast)=(\bar\beta,0)$; $1\le k\le N$: $x_\ast\in X_1\subseteq X_k$ and $(\mathrm I_k)$.
- (C5): $e_k:=\beta_k(\tau_k)-\bar\beta-s\,t_k$; $e_0=0$ by (C4); $e_{k+1}=e_k+\big[\beta_{k+1}(\tau_{k+1})-\beta_k(\tau_k)-s\,l_k\big]$, so $|e_{k+1}|\le|e_k|+\delta_{k+1}$ by (C3), (H1). $\square$

**Remark 3.1** (what is used). (H1), (H2) are applied only to pairs $(u,v)=(T_kx,T_{k+1}x)$, $x\in X_{k+1}$, for which $\mathrm{Lives}_k(u)$, $\mathrm{Lives}_{k+1}(v)$, $(\beta_{k+1}(v),\mu_{k+1}(v))\in W_{k+1}$ hold; Corollary S2 remains true [PROVED, same proof] if these three statements are added to the premises of (H1) and (H2). (H4) is applied only to $X=X_{k+1}\subseteq W_N$. By Remark 2.2(ii), (H2) may be weakened to $\mu_k(u)\ge\rho_k$, resp. $\mu_k(u)\le-\rho_k$.

**Remark 3.2** (general coupling windows) [PROVED, same proof]. Replace $\mathrm{floor}_k,\mathrm{ceil}_k$ by reals $A_k\le B_k$ with $A_k<B_k$ ($k\ge1$), and (H1) by $|\beta_{k+1}(v)-\beta_k(u)-\kappa_k|\le\delta_{k+1}$ with reals $\kappa_k$, $\delta_{k+1}\ge0$. If
$$A_{k+1}-\kappa_k+\delta_{k+1}<A_k,\qquad B_{k+1}-\kappa_k-\delta_{k+1}>B_k\qquad(0\le k\le N-1),\tag{3.6}$$
then for every $p\in[A_0,B_0]\times\lbrace0\rbrace$ there is a trail with (C1)–(C3), (C6), $\beta_k(\tau_k)\in[A_k,B_k]$, $|\mu_k(\tau_k)|\le\rho_k$, $(\beta_0(\tau_0),\mu_0(\tau_0))=p$ and $|\beta_k(\tau_k)-\beta_0(\tau_0)-\sum_{j<k}\kappa_j|\le\sum_{j<k}\delta_{j+1}$. ((3.6) replaces (3.4), (3.5): $\beta_{k+1}(v)=A_{k+1}\Rightarrow\beta_k(u)\le A_{k+1}-\kappa_k+\delta_{k+1}<A_k$; $\beta_{k+1}(v)=B_{k+1}\Rightarrow\beta_k(u)\ge B_{k+1}-\kappa_k-\delta_{k+1}>B_k$.) (3.6) forces $B_k-A_k>(B_0-A_0)+2\sum_{j<k}\delta_{j+1}$ for $k\ge1$; the choice of §3.1 is $\kappa_k=s\,l_k$, $A_k=\mathrm{floor}_k$, $B_k=\mathrm{ceil}_k$, for which (3.6) is (3.4), (3.5).

### 3.3 Sufficient condition for the mass gate

**Lemma M** [PROVED]. Fix $k\le N-1$; $L_k>1$, $z_->0$, $\sigma_k\ge0$, $\rho_{k+1}>0$, $\rho_k\ge0$. Assume: for all $(u,v)$ with $\mathrm{Relays}_k(u,v)$ and $|\mu_{k+1}(v)|\le\rho_{k+1}$ there is a real $z=z(u,v)\ge z_-$ with
$$|\mu_k(u)-z\,L_k\,\mu_{k+1}(v)|\le\sigma_k,\tag{3.7}$$
and
$$z_-L_k\,\rho_{k+1}-\sigma_k>\rho_k .\tag{3.8}$$
Then (H2) holds at level $k$.

*Proof.* $\mu_{k+1}(v)=\rho_{k+1}$: $\mu_k(u)\ge zL_k\rho_{k+1}-\sigma_k\ge z_-L_k\rho_{k+1}-\sigma_k>\rho_k$ ($z\ge z_-$, $L_k\rho_{k+1}>0$). $\mu_{k+1}(v)=-\rho_{k+1}$: $\mu_k(u)\le-zL_k\rho_{k+1}+\sigma_k\le-z_-L_k\rho_{k+1}+\sigma_k<-\rho_k$. $\square$

An upper bound $z\le z_+$ is not used.

### 3.4 Window recursion

**Lemma R** [PROVED]. $z_->0$; $L_k>1$, $\sigma_k\ge0$ ($0\le k\le N-1$), $\sigma_0>0$;
$$\rho_0:=0,\qquad\rho_{k+1}:=\frac{2(\rho_k+\sigma_k)}{z_-L_k}.$$
Then:

(i) $\rho_k>0$ for $1\le k\le N$, and (3.8) holds for every $k$:
$$z_-L_k\rho_{k+1}-\sigma_k-\rho_k=\rho_k+\sigma_k>0.\tag{3.9}$$

(ii)
$$\rho_k=\sum_{j=0}^{k-1}\sigma_j\prod_{i=j}^{k-1}\frac{2}{z_-L_i}=\sum_{j=0}^{k-1}\sigma_j\Big(\frac2{z_-}\Big)^{k-j}e^{-(t_k-t_j)}.\tag{3.10}$$

(iii) If $L_i\ge3$ for all $i$, with $q:=\dfrac{2}{3z_-}$:
$$\rho_k\le\sum_{j=0}^{k-1}\sigma_j\,q^{\,k-j},\qquad\text{in particular}\quad\rho_N\le\sum_{j=0}^{N-1}\sigma_j\,q^{\,N-j}.\tag{3.11}$$

(iv) If moreover $z_->\tfrac23$ and $\sigma_j\le\bar\sigma$ for all $j$:
$$\rho_k\le\bar\sigma\,\frac{q}{1-q}=\frac{2\bar\sigma}{3z_--2}\qquad(0\le k\le N).\tag{3.12}$$

*Proof.* (i) $\rho_1=2\sigma_0/(z_-L_0)>0$; $\rho_k>0,\sigma_k\ge0\Rightarrow\rho_{k+1}>0$; $z_-L_k\rho_{k+1}=2\rho_k+2\sigma_k$; $\rho_k+\sigma_k>0$ ($k=0$: $\sigma_0>0$; $k\ge1$: $\rho_k>0$). (ii) Induction: $\rho_{k+1}=\frac{2}{z_-L_k}\rho_k+\frac{2}{z_-L_k}\sigma_k=\sum_{j<k}\sigma_j\prod_{i=j}^{k}\frac{2}{z_-L_i}+\sigma_k\prod_{i=k}^{k}\frac2{z_-L_i}$; $\prod_{i=j}^{k-1}L_i^{-1}=e^{-(t_k-t_j)}$. (iii) $\frac{2}{z_-L_i}\le q$. (iv) $\sum_{r\ge1}q^r=\frac q{1-q}$, $q<1$. $\square$

**Corollary 3.3** [PROVED from the hypotheses named]. Let $\sigma_k$, $z_-$ be as in Lemma R, $\rho_k$ defined by its recursion, and assume (S-i), (S-ii), (H1), (H3), (H4) and (3.7) for every $k\le N-1$ (each with the $\rho_{k+1}$ of the recursion). Then (C1)–(C6) hold, with $|\mu_N(\tau_N)|\le\rho_N$ given by (3.10) and bounded by (3.11), (3.12) under their hypotheses. (Lemma R(i) gives (3.8); Lemma M gives (H2); Corollary S2.)

In (3.7) the number $\sigma_k$ must bound the remainder on the whole window $|\mu_{k+1}(v)|\le\rho_{k+1}$, while $\rho_{k+1}$ is defined from $\sigma_k$: (3.7) and the recursion are one joint condition on the pair $(\sigma_k,\rho_{k+1})$.

## 4. Relation to the October interface

### 4.1 Dictionary

Fixed $N$, $p$ (period index), `R : Recipe a`, `a : Levels G`.

| §3 | October | pointer |
|---|---|---|
| level $k$ | `m` | `S/YM/Shoot/Criteria.lean:74,88` |
| $R_k$ | `Rep G (a.S.side k p)` | `S/YM/RG/History.lean:165-171` |
| $\beta_k$ | `Rep.beta` | `History.lean:170` |
| $\mu_k$ | none; the scalars of `Rep` are `beta`, `v` | `History.lean:170-171` |
| $\mathrm{Lives}_k$ | `Lives R N k p` (fields `path`, `point`, `clip`, `valid`, `loads`) | `Criteria.lean:74-79` |
| $\mathrm{Relays}_k$ | `Recipe.Relays N k p` (fields `link`, `drift`, `continues`) | `Criteria.lean:88-91` |
| (H1) | field `Relays.drift` | `Criteria.lean:90` |
| $\mathrm{Starter}$ | `Recipe.Starter N p` (fields `scalars`, `raw`, `inits`) | `Criteria.lean:93-96` |
| $\mathrm{Surface}_k(T,X)$ | `Curve (a.budget k) T X`, `X : Set ℝ` (fields `beta`, `v`, `reg`, `forced`, `continuous`) | `Criteria.lean:51-57` |
| (S-i), first coordinate | field `Curve.beta` | `Criteria.lean:52` |
| (S-ii) | `Curve.mono` | `Criteria.lean:59-61` |
| $s$, $s>0$ | `G.slopeConstant`; `Gauge.slopeConstant_pos` (hyp. `G.Simple`) | `S/YM/Gauge/Colors.lean:184`; `S/YM/Gauge/Casimir.lean:174` |
| $L_k$, $l_k>0$ | `(a.S.block k).val`, `Real.log (a.S.block k).val`; `block_large : 3 ≤ (block m).val` | `Criteria.lean:90`; `S/YM/Lattice/Scale.lean:31`; `S/YM/Shoot/Reach.lean:83-85` |
| $t_k$ | `a.S.scale k`; `scale_zero`, `scale_succ` | `Scale.lean:115,122,124` |
| $\bar\beta>0$ | `a.clock.bar`, `bar_pos` | `History.lean:67-68` |
| $\mathrm{floor}_k$, $\mathrm{ceil}_k$ | `floorBeta a k`, `ceilBeta a k` | `Reach.lean:57-58` |
| $\delta_{k+1}\ge0$ | `(a.params (k+1)).drift`; `Stage.drift_ge` | `Criteria.lean:90`; `History.lean:52,61` |
| $\delta_{k+1}\le\frac s4l_k$ | `Drifting a` | `Reach.lean:70-71` |
| (3.4), (3.5) | `gates` (hyp. `Relays`, `G.Simple`, `Drifting a`) | `Reach.lean:81-90` |
| (H3) | `Issues.initial`: `F` on `band a N`, `(F β).beta = β`, `Lives`, `Starter` | `Criteria.lean:100-101` |
| (H4) | `Issues.advances`: for all `l ≤ u`, `Curve … Q (Icc l u)`, premise `Lives ∧ (Q x).beta ∈ band a (m+1)` | `Criteria.lean:102-106` |
| $[\mathrm{floor}_k,\mathrm{ceil}_k]\subseteq[\hat\beta_k/2,2\hat\beta_k]$ | `limits` (hyp. `G.Simple`); `band`; `hatBeta` | `Reach.lean:60-68`; `Criteria.lean:63`; `History.lean:79` |
| trail $(\tau_k)$; (C1)–(C4) | `Trail a p`; `Competes R p N 0` (fields `prices`, `fromTop`, `persists`) | `Reach.lean:93,95-98` |
| Corollary S2 | `successful` | `Reach.lean:156-157` |
| (C5) | `hd` inside `trajectory`, with `βCost` | `S/YM/Shoot/Race.lean:19-21,26-33` |
| Theorem S, $n=1$ | `narrow` and the induction `steps` | `Reach.lean:18-20,112-154` |
| Remark 3.2 with $A_0=B_0=b$, $A_k=\mathrm{floor}_k$, $B_k=\mathrm{ceil}_k$ ($k\ge1$), (3.6) non-strict at $k=0$ (Remark 2.2(ii)) | `trial` (target `b`, `NearTarget a b`: distance of `b` to `bar` at most `min (bar/2) (jump a 0/4)`), `bottom_gates` | `S/YM/Extension/UV/Shoot.lean:13-15,25,33` |

DERIVED (`limits`, `Reach.lean:60-68`): $\mathrm{floor}_k-\hat\beta_k/2=\bar\beta/2>0$ and $2\hat\beta_k-\mathrm{ceil}_k=\bar\beta>0$, $\hat\beta_k=\bar\beta+s\,t_k$. Hence the premise of (H4) on the first coordinate, $\beta_{k+1}(Qx)\in[\mathrm{floor}_{k+1},\mathrm{ceil}_{k+1}]$, is stronger than the October premise `(Q x).beta ∈ band a (m+1)`, i.e. (H4) asks less of the one-step producer; and (C4) implies the October conclusion `Competes.prices`: $\beta_k(\tau_k)\in$ `band a k`. `steps` converts between the two at `Reach.lean:127,147` (`h1 hx`, `(limits a h i).2 (X hx)`).

### 4.2 The October argument in the notation of §2 (DERIVED from `Reach.lean:112-159`)

$n=1$, $W_k=[\mathrm{floor}_k,\mathrm{ceil}_k]$, $x$ = bare coupling (`(F β).beta = β`, `Criteria.lean:101`), $c_k(x)$ = `(F x k).beta`. The induction `steps` (`Nat.decreasingInduction`, `Reach.lean:117`) carries an interval $I_k=[l_k,u_k]$ with
$$I_k\subseteq I_{k+1},\qquad c_k(l_k)=\mathrm{floor}_k,\qquad c_k(u_k)=\mathrm{ceil}_k,\qquad c_j(I_k)\subseteq[\hat\beta_j/2,\,2\hat\beta_j]\ \ (k\le j\le N)\qquad(\texttt{Reach.lean:113-116},\ \texttt{Competes.prices}\ \texttt{:96}).$$
Inside the step, `narrow` gives $c_k(I_k)\subseteq W_k$ (`MapsTo`, `:136`), exported as membership in `band a k` through `limits` (`:147`).
Base (`:119-130`): $I_N=W_N$, `Issues.initial` restricted by `limits` and `Curve.mono`. Step (`:131-154`): `Issues.advances` on $I_{k+1}$ (`:133`); `gates` at $l_{k+1}$ and $u_{k+1}$ (`:134-135`); `narrow` applied to $x\mapsto c_k(x)$ on $I_{k+1}$ (`:136`); restriction by `Curve.mono` (`:152`). End (`successful`, `:156-159`): $x=l_0$, $c_0(l_0)=\mathrm{floor}_0=\bar\beta$.

In §2 terms: $I_k\subseteq X_k$ is one sub-interval of the preimage, selected at every level; Theorem S selects nothing before the last step.

### 4.3 Replacing `Icc l u` by compact subsets of $\mathbb R^2$

**(a) Meaning of `Curve` on a compact $X\subset\mathbb R^2$.** For `T : ℝ × ℝ → Rep′` (a representation type with one more scalar `mu`; no such type exists in the October source) and `X : Set (ℝ × ℝ)`:

- `beta : ContinuousOn (fun x => (T x).beta) X`, `mu : ContinuousOn (fun x => (T x).mu) X`: (S-i);
- `v`, `reg`, `forced`, `continuous`: the texts of `Criteria.lean:53-57` with `𝓝[X] x` the neighbourhood filter of $x$ within $X\subseteq\mathbb R^2$.

DERIVED (`Criteria.lean:52-57`): the five fields are stated through `ContinuousOn` (`beta`, `v`), membership in `X` (`reg`, `forced`) and `𝓝[X] x` (`continuous`) only; these are defined for subsets of an arbitrary topological space, so only the parameter type changes. DERIVED (`Criteria.lean:59-61`): the proof of `Curve.mono` is `ContinuousOn.mono`, `nhdsWithin_mono` and restriction of the two constancy clauses; it gives (S-ii) for arbitrary subsets. Continuity is that of the restriction to $X$ in the subspace topology; no extension of `T` to a neighbourhood of $X$ in $\mathbb R^2$ is part of the notion (compare `Reach.lean:6-9`: "Do not extend a representation outside its survival interval and claim norm continuity there"). The proof of Theorem S extends only the real functions $c_k^i$ (Lemma E), never $T_k$ (Remark 2.6).

DERIVED (`Reach.lean:112-154`): the shooting itself uses of `Curve` only the field `beta` (`ht.beta`, `:136`) and `Curve.mono` (`:128,152`); the fields `v`, `reg`, `forced`, `continuous` are passed to `Issues.advances` (`hc`, `:133`). Correspondingly §3 uses of $\mathrm{Surface}_k$ only (S-i), (S-ii).

**(b) Domain of `advances`.** `Issues.advances` is required on `Icc l u` for all `l ≤ u` (`Criteria.lean:102-106`) and is applied in `steps` to the interval returned by `narrow`. In §3 it is applied to $X_{k+1}$, about which only compactness and $c_{k+1}(X_{k+1})=W_{k+1}$ (Remark 2.3) are known; therefore (H4) is stated for every nonempty compact $X$. FORMAL: the scalar reset stage (`Response s t μ F`, `Response.continuous`, `solve`, `Response.balance_solve`, `S/YM/UVNext/COUPLING_RESET/Root.lean:27-31,54,60,80`; `correct`, `advance`, `S/YM/UVNext/COUPLING_RESET/Advance.lean:105,157-162,175-178`) is stated for `s : Set ℝ`, conditional on `Income B N m p q s Q V F` and `Remainder B N m p q s Q V F`. Their suppliers are stated on `Icc l u` only: `Supplier.hands` (`S/YM/UVNext/COUPLING_RESET/Stability.lean:44-47`), `Offering.holds` (`S/YM/AnalyticBridge/VERIFIED_RESET_STEP/Downstream.lean:77-81`, `let s := Icc l u`), produced by `glazing` (`S/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Rain/Glazing.lean:97-104`), which uses `Set.left_mem_Icc` (base point) and `isCompact_Icc`. Hence the October one-step theorem as proved is available on intervals only; a version on compact subsets of the plane is a new statement. DERIVED (`Root.lean:54-58`): the proof of `Response.continuous` uses the parameter set only through `𝓝[s] x` (`self_mem_nhdsWithin`) and `Response.transport`. `Response` has one real unknown (`F : ℝ → ℝ → ℝ`, `gain`, `Root.lean:29`); a two-unknown analogue for $(\beta,\mu)$ is not in the source (§5, item 2).

**(c) `narrow` has no analogue for rectangles.** `narrow` (`Reach.lean:18-20`): $x\le y$, $f$ continuous on $[x,y]$, $f(x)\le d\le u\le f(y)$ $\Rightarrow$ $\exists z\in[x,y]$, $w\in[z,y]$: $f(z)=d$, $f(w)=u$, $f([z,w])\subseteq[d,u]$.

Statement (N2) of the same form in the plane: for $K=[0,1]^2$, reals $a^i<b^i$, $c:K\to\mathbb R^2$ continuous with $c^i\le a^i$ on $K\cap\lbrace x^i=0\rbrace$ and $c^i\ge b^i$ on $K\cap\lbrace x^i=1\rbrace$, there is $K'=[z^1,w^1]\times[z^2,w^2]\subseteq K$ with $c^i=a^i$ on $K'\cap\lbrace x^i=z^i\rbrace$, $c^i=b^i$ on $K'\cap\lbrace x^i=w^i\rbrace$ ($i=1,2$).

(N2) is false [PROVED]: $a^i=-1$, $b^i=1$,
$$c(x)=4\big(2(x^1-\tfrac12)-(x^2-\tfrac12),\ (x^1-\tfrac12)+2(x^2-\tfrac12)\big).$$
Faces: $x^1=0$: $c^1=-4-4(x^2-\tfrac12)\in[-6,-2]$; $x^1=1$: $c^1\in[2,6]$; $x^2=0$: $c^2=4(x^1-\tfrac12)-4\in[-6,-2]$; $x^2=1$: $c^2\in[2,6]$. For any $K'$: $c^1(z^1,x^2)=8(z^1-\tfrac12)-4(x^2-\tfrac12)$ is strictly decreasing in $x^2$, so $c^1=-1$ on $K'\cap\lbrace x^1=z^1\rbrace$ forces $z^2=w^2$; then $K'\cap\lbrace x^2=z^2\rbrace=K'\cap\lbrace x^2=w^2\rbrace=K'$ and $c^2=-1$, $c^2=1$ on it: contradiction.

Consequently the invariant of `steps` (a product domain with prescribed values on its faces, `Reach.lean:113-116`) cannot be propagated with axis-parallel product sub-domains (the faithful planar form of `narrow` also requires $c(K')\subseteq\prod_i[a^i,b^i]$, `Reach.lean:20`; inclusion and the face inequalities force the face equalities, so the same example refutes it); in §2 it is replaced by: $X_k$ compact, the gate chain (G3) for the extensions $g_k$, one application of Lemma 1.2 on $W_N$, and Step 7. A variant of (N2) with $K'$ a homeomorphic image of a rectangle is not examined here and is not needed.

**(d) What replaces `steps` and `successful`.** `steps` (`Reach.lean:112-116`) exports, for every $m\le N$: `∃ l u, l ≤ u ∧ ∃ F`, `Competes R p N m (F x)` for `x ∈ Icc l u`, `Curve (a.budget m) (fun x => F x m) (Icc l u)`, `(F l m).beta = floorBeta a m`, `(F u m).beta = ceilBeta a m`. Planar counterpart [PROVED: proof of Corollary S2, items 2–3, and Remark 2.3], for $1\le m\le N$: $X_m\subseteq W_N$ nonempty compact; for all $x\in X_m$ and $m\le j\le N$: $\mathrm{Lives}_j(T_jx)$, $c_j(x)\in W_j$, $\mathrm{Relays}_j(T_jx,T_{j+1}x)$ ($j<N$), $\mathrm{Starter}(T_Nx)$; $\mathrm{Surface}_m(T_m|_{X_m},X_m)$; $c_m(X_m)=W_m$. `successful` (`Reach.lean:156-157`) corresponds to (C1)–(C4).

**(e) Unchanged.** `races` (`Race.lean:67-82`) and `trajectory` (`Race.lean:23-53`) consume, for each $(N,p)$ separately, one trail with `Competes R p N 0` and `(T 0).beta = a.clock.bar` (`choose f hf hZ`, `Race.lean:69`); they do not refer to `Curve`, `Icc` or `narrow`. A record of the type `History.Selected` (`History.lean:234-240`) has no clause for $\mu$; (C4) would supply $\mu_0(\tau_0)=0$ for such a clause.

## 5. Not proved here

Corollary S2 and Corollary 3.3 are implications. For the Wilson–Majorana measure none of their hypotheses is established in the October source or in the project packets:

1. **(H3) initial.** No source defines $R_N$, $\mathrm{Lives}_N$, $\mathrm{Surface}_N$, $\beta_N$, $\mu_N$ for the bare Wilson–Majorana density as a function of (gauge coupling, bare mass) on a rectangle $W_N$. October: `Issues.initial` is produced for the pure gauge law (`hops`, `S/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Graces/Eagles.lean:40`; `Starter.raw : u.eval = bare u.beta`, `Criteria.lean:95`). PROJECT: input class of the small-field packet, mass coefficient inside $V_j$ (`D13:140,164`).

2. **(H4) advances.** A one-step theorem mapping a level-$(k{+}1)$ class into the level-$k$ class, with continuity on arbitrary compact $X\subset\mathbb R^2$ and two normalization conditions solved per step. October: one condition, one unknown (`Response`, `Root.lean:27-31`; `Reset.lean` residual, `D13:373`). PROJECT: "no theorem mapping an input class into itself" (`D13:385`); gate C15 open (`cat:2674-2712`). (H4) is needed on a two-sided mass window $[-\rho_{k+1},\rho_{k+1}]$; PROJECT statements for negative bare mass are restricted (`cat:2615`: "Signed negative mass retains the absolute-Pfaffian density estimate, but the physical normalization comparison and the required critical conditional/composite bounds remain unproved").

3. **(H1) with the Wilson–Majorana slope.** PROJECT one-loop statement (`col:409-411`, eq. (16)): $[g_{3a}^{-2}-g_a^{-2}]_{\rm one\ loop}=-\frac{6}{(4\pi)^2}\log9+c_W-c_{\rm coarse}$; "It is not evaluated numerically here and is not set equal to zero" (`col:416-417`). DERIVED arithmetic: with $\beta=g^{-2}$, $L_k=3$, level $k+1$ at spacing $a$, level $k$ at spacing $3a$: $\beta_{k+1}-\beta_k=\frac{3}{4\pi^2}\log3-(c_W-c_{\rm coarse})$ at one loop, i.e. $s=\frac{3}{4\pi^2}$ if the constant is carried by $\delta_{k+1}$ or by $\kappa_k$ (Remark 3.2). No source bounds the full remainder (`cat:2755`: "The coefficient six supplies a perturbative guide. It does not establish the interacting renormalization trajectory"; gate C16 open, `cat:2737-2761`). The inequality $\delta_{k+1}\le\frac s4l_k$ reads $\delta_{k+1}\le\frac{3}{16\pi^2}\log3\approx0.0209$ for $L_k=3$; October obtains `Drifting` by choosing the block sizes after the drift allowances (`Large.kick`, `S/YM/Price/Intent.lean:43`; `Drifting.pay`, `Reach.lean:73-79`), whereas the project block side is $3$ (`D13:48-54`). If $\delta_{k+1}\le\frac s4l_k$ fails, Remark 3.2 applies with windows satisfying (3.6), and (H4) is then required on those windows.

4. **(H2) mass gate, (3.7).** No source defines $\mu_k$ (a renormalization condition for the gluino mass at level $k$) or bounds its one-step response. PROJECT: "The Wilson mass is allowed and receives additive relevant renormalization. No axial Ward identity removes it. … Finding the interacting critical mass or controlling its trajectory is not proved here" (`col:429-433`); gate B08, item 1: "Specify a gauge-invariant renormalization condition defining the soft gluino mass and prove the required bare trajectory exists in the interacting theory" (`cat:1085`). The mass map recorded in `D13` §8.1 (`D13:231`) is the free one on a flat reducing channel (`cc:65-69`): $D_b(0;m)=\frac{2bm}{2+(b-1)m}$, $b=3^j$. DERIVED from that formula: $D_{3b}(0;m)=\dfrac{3D_b(0;m)}{1+D_b(0;m)}$, which has the form (3.7) with $L_k=3$, $z=(1+\mu_{k+1})^{-1}\in[(1+\rho_{k+1})^{-1},(1-\rho_{k+1})^{-1}]$ for $\rho_{k+1}<1$, $\sigma_k=0$. "Applying the same mass-coordinate test to an interacting remainder requires the actual matching theorem; it is not proved by the free calculation" (`cc:88-90`).

5. **Joint smallness.** In Corollary 3.3 the remainder bound $\sigma_k$ must hold on the window of radius $\rho_{k+1}=2(\rho_k+\sigma_k)/(z_-L_k)$ and for all couplings in $[\mathrm{floor}_{k+1},\mathrm{ceil}_{k+1}]$; (3.11), (3.12) require $L_k\ge3$ and, for (3.12), $z_->\frac23$. No source provides $z_-$, $\sigma_k$.

6. **Meaning of the selected point.** (C4) gives $\beta_0(\tau_0)=\bar\beta$, $\mu_0(\tau_0)=0$ at fixed $N$. Not proved: uniqueness of $(b_\ast,m_\ast)$; convergence or any regularity in $N$ beyond (C5), (C6); that $\mu_0=0$ for a given definition of $\mu_k$ realizes the chiral or supersymmetric point (`cat:2761`: "proving that its selected trajectory realizes the required chiral critical surface belongs to the separate mass/chirality gate").

7. **Number of parameters.** Theorem S holds for every $n$; Corollary S2 tunes two. PROJECT extraction lists 1 vacuum, 6 mass, 40 kinetic, 21 curvature channels (`D13:208`). No source shows that the remaining channels satisfy gates of the form (2.1) or need no tuning.

No project milestone is closed by this file.

## 6. Check script

`14_coupled_shooting_check.py` (run: `python3 -I -B 14_coupled_shooting_check.py`; output `14_coupled_shooting_check.json`; numpy; fixed seeds; 4 s). It proves nothing; it asserts:

- A1 (exact rationals, 6000 cases): (3.4), (3.5), and $\hat\beta_k/2\le\mathrm{floor}_k\le\mathrm{ceil}_k\le2\hat\beta_k$.
- A2 (exact, 300 cases): recursion of Lemma R equals (3.10); (3.9); (3.11); (3.12).
- A3 (exact, 4000 cases): $D_b^{-1}-\frac{1-b^{-1}}2=\frac1{bm}$ and $D_{3b}=3D_b/(1+D_b)$ for the formula quoted in §5 item 4.
- A4 (exact): the face values and the strict monotonicity used in §4.3(c).
- B1–B4 (float64): a toy flow with $N=5$, $L_k\in\lbrace3,5\rbrace$, $\delta_{k+1}=\frac s4l_k$, one-step maps satisfying (H1) and (3.7) (the coupling map is not monotone at two levels): one-step gates on the faces of $W_{k+1}$; strict signs of $c_0-(\bar\beta,0)$ on the faces of $W_N$ (2.6); a zero of $c_0-(\bar\beta,0)$ located by bisection on the winding number, with (C4), (C5), (C6) at the zero; the same for three targets $p\in W_2$ (Remark 2.3).

## 7. Review record

Three separately attributed AI reviewers (lenses: topology, interface, mass; Claude subagents distinct from the author) attempted refutation; none refuted a main statement. Disposition of their objections:

| # | location | objection | disposition |
|---|---|---|---|
| 1 | §4.3(b) | the October producer is not available on arbitrary parameter sets: `Income`/`Remainder` are supplied on `Icc l u` only | accepted; sentence replaced |
| 2 | §4.1, rows (H4), Corollary S2, Theorem S $n=1$ | (H4) is weaker than `Issues.advances` in the premise (windows inside the band) and strictly stronger in the domain: it is applied to $X_{k+1}$, which can be disconnected (exact example, `scratch_review/S_interface_check.py`, B1–B2: $n=1$, $N=2$, $X_1=[5/44,5/12]\cup[7/12,31/36]$); neither implies the other; `steps` also exports an interval invariant that Theorem S does not | accepted; recorded here. Consequence for the route: the two-parameter one-step theorem must be proved on every nonempty compact parameter set, not only on rectangles |
| 3 | §3.1, §4.1 | $N=0$ not covered; `races` uses $N=0$ | accepted: for $N=0$, $W_0=\lbrace(\bar\beta,0)\rbrace$, $\tau_0:=F(\bar\beta,0)$; (C1), (C2), (C4)–(C6) are (H3), (C3) is empty |
| 4 | §4.3(c) | (N2) omits the inclusion clause of `narrow`; the refutation covers axis-parallel products only | accepted; sentence restricted. A curvilinear counterexample is in the topology review (`scratch_review/S_topology_pl_attempt.py`) and is not needed |
| 5 | §1 | bibliographic data quoted from memory | locators checked by the reviewer except Hatcher's corollary number; text updated |
| 6 | Remark 2.2(i) | strictness $a_N^i<b_N^i$ is also used in Step 6 (Lemma 1.2 on $W_N$) | accepted |
| 7 | Remark 2.1 | $a_0^i,b_0^i$ enter Lemma E at $k=0$ as thresholds on the disjoint sets $P^\pm$ of level 1; only the relation $a_0^i\le b_0^i$ is unused except through $p\in W_0$ | accepted (wording) |
| 8 | §3.4 Lemma R | for increasing $L_k$ with $z_-\le2/3$ the bounds (3.11), (3.12) are not uniform although $\rho_N$ is bounded | accepted. Addition [re-derived by the reviewer]: for $k_0\ge0$, $\Lambda:=\min_{i\ge k_0}L_i$, $z_-\Lambda>2$, $\sigma_j\le\bar\sigma$: $\rho_k\le(2/(z_-\Lambda))^{k-k_0}\rho_{k_0}+2\bar\sigma/(z_-\Lambda-2)$; with factor $\theta\in(1,3z_-)$ in place of 2 the margin in (3.8) is $(\theta-1)(\rho_k+\sigma_k)>0$ |
| 9 | §3.4, §5 item 4 | $z_-$ and $\sigma_k$ form one joint condition with $\rho_{k+1}$; Lemmas M, R hold with level-dependent $z_{-,k}$; a consistent instance: $L=3$, $z_-=9/10$, $\sigma_k=7/180$ | accepted |
| 10 | §5 item 4 | digest 13 (lines 208–216) records six first-step mass coefficients with $|\cdot|\le\epsilon/2$; no source defines a scalar $\mu_k$ at every level | accepted |
| 11 | §6 | the script samples $z_->2/3$ only and its toy maps are global compositions; it does not exercise maps defined only on $X_{k+1}$ | accepted; independent wider checks in `scratch_review/S_mass_check.py` (1500 cases, 618 with $z_-\le2/3$) and `scratch_review/S_topology_pl_attempt.py` (non-factorized piecewise linear maps) pass |

The repair pass of the workflow did not run (usage limit); items 1, 3–7 were applied by the host, items 2, 8–11 are recorded here without rewriting the corresponding sections.

