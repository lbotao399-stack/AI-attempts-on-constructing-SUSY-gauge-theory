# Exact connected-source bound behind one ultraviolet step

Task [#112][task], `october-pure-reproduction`. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `ym_proof_understanding`. Date: 25 November 2026. Project input: `682f6360f0271a86f725d44f710d76970e974520`.

Primary source: committee `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/submission/`; original submission `3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

**Reconstructed here:** the exact source-name-to-site estimate, the connected-family summation bound `forest_price`, and their numerical use in `branch → closeup → Menu.stroke → Duty.pre`. The equalities retain the complete source polynomial and the actual gauge configurations. Every mathematical identifier below is an identifier used in the cited source, with its local domain stated when first used.

**Still imported:** the physical production of the `Volant` certificate. Its precise remaining analytic inputs are isolated in Section 8. This note does not claim a fresh Lean verification or a reconstruction of every estimate producing that certificate.

## 1. The full source object and the meaning of its bound

In `MergeProof/Accent.lean`, `V` is a finite type of source names and `B : Census V` specifies its allowed finite sets of names. A polynomial `Poly B` contains the coefficient for every allowed set. The source's `B.quiet` is the empty set; `B.fire i` is the singleton containing the name `i`. Distinct names remain distinct even when their physical positions coincide.

For positive weights `w : V → ℝ`, the source definitions are

\[
\operatorname{Poly.toll}(w,i)=\prod_{j\in i.\mathrm{val}}w(j),
\qquad
\operatorname{Poly.price}(w,a)
=\sum_{i:B.\mathrm{Mode}}
 \operatorname{Poly.toll}(w,i)\,\|a.\mathrm{part}(i)\|.
\]

The source's `Sheet B` is a real function on the same complete finite set of allowed source sets. Its nonnegative majorant is priced by

\[
\operatorname{wordsPrice}(w,v)
=\sum_{i:B.\mathrm{Mode}}\operatorname{Poly.toll}(w,i)v(i).
\]

`Loci w F a` means that there exists one such `v ≥ 0` with

\[
\forall U,\ \forall i:B.\mathrm{Mode},\qquad
\|(F(U)).\mathrm{part}(i)\|\leq v(i),
\qquad
\operatorname{wordsPrice}(w,v)\leq a.
\]

Thus the majorant is chosen before the configuration `U` is varied. The bound does not rely on cancellation between source coefficients. [Definitions][accent] · [Source weights][weight] · [Majorants][nil]

For a finite four-dimensional torus `Site n`, a support assignment `S : I → Support n`, and a real family `a : I → ℝ`, the source's `Hit S b a e u` means

\[
\forall x:\mathrm{Site}\,n,\qquad
\operatorname{SumBudget}
\left(
i\mapsto
\begin{cases}
a(i)\exp\!\left(e\,\operatorname{coverNumber}(b,S(i))\right),
 &x\in S(i),\\
0,&x\notin S(i)
\end{cases};
u\right).
\]

`SumBudget` requires nonnegative summands, their summability, and a sum at most the stated bound. `coverNumber b S(i)` is the source's native connected-cover cost; its geometry is not replaced by the cardinality of a chosen subset of physical sites.

The complete definition

\[
\operatorname{Towed}(w,S,F,b,e,u)
\]

asserts the existence of a summable family `a` satisfying that `Hit` bound and `Loci w (F i) (a i)` for every address `i`. [Hit][tree] · [Towed][accent]

For `R : Rep G n`, complete singleton source functions `Φ` and `ωs`, and higher source functions `H,K`, the full source density is exactly

\[
\begin{aligned}
&\operatorname{restore}(R,\Phi,\mathrm{ωs},H,K,U)\\
&=\exp(R.\mathrm{exponent}(U))\,
\operatorname{Poly.pass}\!\left(
 \operatorname{Mach}\!\left(B,i\mapsto\Phi(i,U)\right)
 +\sum_{i:\mathrm{Support}\,n}H(i,U)\right)\\
&\quad\cdot
\operatorname{field}\!\left(
 p\mapsto
 \operatorname{bar}(R.\mathrm{activities},B,U,p)
 +\operatorname{Mach}\!\left(B,i\mapsto\mathrm{ωs}(i,p,U)\right)
 +K(p,U),\
 \operatorname{flags}(R.p.\mathrm{threshold},U)\right).
\end{aligned}
\]

The real exponential acts as a scalar on the polynomial. `Poly.pass` is the source's finite nilpotent exponential,

\[
\operatorname{Poly.pass}(a)
=\sum_{j=0}^{\operatorname{Fintype.card}(V)}
\frac{a^j}{j!}.
\]

It is not the scalar complex exponential applied independently to coefficients. The source's `Served` certificate asserts equality with this complete `restore` expression, together with `Carton` locality and the two `Towed` estimates. [Restore and Served][accent] · [Finite exponential][truncated]

## 2. Convert source-name bounds to site bounds with the exact price

Use the local parameters of `Extra/MULTISOURCE_BOUNDS/Root.lean`:

- `o : V → Site n` assigns a physical position to every source name.
- `μ : ℕ` bounds the number of names at each site:
  \[
  \forall y:\mathrm{Site}\,n,\qquad
  \#\{i:V\mid o(i)=y\}\leq\mu.
  \]
- `mode : ι → Finset V` and `X : ι → Support n` retain the entire name set and tested support of each address.
- `f : ι → ℝ` is nonnegative; `c ≥ 0`.
- `M : ℕ` is the cover radius and `a : ℝ` is the output cover exponent.

The hypotheses of `root_hit` are

\[
\begin{gathered}
\forall i,\ f(i)>0\ \Longrightarrow\
\exists v\in\operatorname{mode}(i),\quad o(v)\in X(i),\\
\forall v:V,\qquad
\sum_{\substack{i:\iota\\v\in\operatorname{mode}(i)}}'
\exp\!\left((a+1)\operatorname{coverNumber}(M,X(i))\right)f(i)
\leq c,
\end{gathered}
\]

with nonnegativity and summability included in the second line. There is no injectivity hypothesis on `o`. The conclusion is

\[
\boxed{
\forall x:\mathrm{Site}\,n,\qquad
\sum_{\substack{i:\iota\\x\in X(i)}}'
f(i)\exp\!\left(a\operatorname{coverNumber}(M,X(i))\right)
\leq
\mu\,\exp(1)\bigl(2(16M+9)\bigr)^4\,c.
}
\]

Here the right side is exactly `μ * siteFactor M * c`. It is independent of the period `n`. [Rooted budget, occupancy and root_hit][root]

### 2.1 The one-unit cover reserve pays the distance to the source

Fix `x ∈ X(i)` with `f(i)>0`, and use a source name `v` from the first hypothesis. The source's `Corona.extent` gives

\[
\operatorname{separation}(o(v),x)
\leq
(4M+2)\operatorname{coverNumber}(M,X(i))+2M.
\]

Consequently,

\[
\begin{aligned}
&1+\operatorname{coverNumber}(M,X(i))
 -\frac{\operatorname{separation}(o(v),x)}{4M+2}\\
&\geq
1-\frac{2M}{4M+2}
=\frac{2M+2}{4M+2}>0.
\end{aligned}
\]

Multiplying the exponential inequality by `f(i) ≥ 0` gives the exact pointwise bound

\[
\begin{aligned}
&f(i)\exp\!\left(a\operatorname{coverNumber}(M,X(i))\right)\\
&\leq
\exp\!\left(1-\frac{\operatorname{separation}(o(v),x)}{4M+2}\right)
\exp\!\left((a+1)\operatorname{coverNumber}(M,X(i))\right)f(i).
\end{aligned}
\]

The proof may now sum over every source name because every added term is nonnegative. Applying the rooted budget at each name yields

\[
\begin{aligned}
&\sum_{\substack{i:\iota\\x\in X(i)}}'
f(i)\exp\!\left(a\operatorname{coverNumber}(M,X(i))\right)\\
&\leq
c\sum_{v:V}
\exp\!\left(1-\frac{\operatorname{separation}(o(v),x)}{4M+2}\right)\\
&\leq
\mu c\,\exp(1)
\sum_{y:\mathrm{Site}\,n}
\exp\!\left(-\frac{\operatorname{separation}(y,x)}{4M+2}\right).
\end{aligned}
\]

The last inequality is `Occupancy.weighted`. Alternative source names at the same site are counted with their full multiplicity. [Extent][fit] · [Weighted occupancy proof][root]

### 2.2 The exact period-independent spatial sum

`torus_kernel` uses the injective cover representative

\[
t(y)=\operatorname{lift}(y-x),
\qquad
\operatorname{Laurent.size}(t(y))
\leq4\,\operatorname{separation}(y,x).
\]

The source's local parameter is

\[
b=\frac{1}{4(4M+2)}>0.
\]

The imported lattice-exponential summation estimate `Laurent.Width.compactPay`, with the source's four-dimensional type `Axis`, gives

\[
\begin{aligned}
&\sum_{y:\mathrm{Site}\,n}
\exp\!\left(-\frac{\operatorname{separation}(y,x)}{4M+2}\right)\\
&\leq
\sum_{y:\mathrm{Site}\,n}
\exp\!\left(-b\,\operatorname{Laurent.size}(t(y))\right)\\
&\leq
\left(2\frac{1+b}{b}\right)^4
=\left(2\left(1+4(4M+2)\right)\right)^4
=\bigl(2(16M+9)\bigr)^4.
\end{aligned}
\]

This proves the displayed `root_hit` bound. The finite-sum argument is applied first to arbitrary finite subsets of `ι`; nonnegativity then supplies summability. No countability assumption on the abstract address type `ι` is needed. The proof body of `root_hit` and the displayed conversion have been reconstructed here; the general `compactPay` theorem is an imported auxiliary estimate.

## 3. The connected-family estimate, including its full exponent

Use the distinct local parameters of `MergeProof/Twigs.lean`:
`X : ι → Support n`, `M : ℕ`, `f : ι → ℝ`, and `a,γ,w : ℝ`. The hypotheses are

\[
\begin{gathered}
a\geq0,\qquad \gamma\geq0,\qquad \forall i,\ f(i)\geq0,\\
\forall x:\mathrm{Site}\,n,\qquad
\sum_{\substack{i:\iota\\x\in X(i)}}'
f(i)\exp\!\left((a+w)\operatorname{coverNumber}(M,X(i))\right)
\leq\gamma,\\
(M+M+1)^4\gamma\leq w.
\end{gathered}
\]

The sums in the middle line have the full `Hit` summability contract. `Spark X s` means that the finite set of addresses `s` is nonempty and connected through intersections of their full supports. For every `x : Site n`, the conclusion is

\[
\boxed{
\sum_{\substack{s:\mathrm{Finset}\,\iota\\
 \operatorname{Spark}(X,s),\
 x\in\bigcup_{i\in s}X(i)}}'
\exp\!\left(
a\,\operatorname{coverNumber}\!\left(M,\bigcup_{i\in s}X(i)\right)\right)
\prod_{i\in s}f(i)
\leq \exp(\gamma)-1.
}
\]

This is exactly `forest_price`. Each address occurs at most once because `s` is a finite set. This theorem has no factorial denominator. The repeated-address logarithmic series has a separate theorem, identified in Section 8. [Exact statement and proof][twigs] · [Connectivity][nodes]

### 3.1 Derive the recursive finite-set bound

`Pack X Y s` means that every connected group of addresses in `s` meets the support `Y`. For finite `D`, the source defines

\[
\begin{aligned}
\operatorname{pouch}(X,D,Y)
&=\{s\subseteq D\mid\operatorname{Pack}(X,Y,s)\},\\
\operatorname{buds}(X,D,Y)
&=\{i\in D\mid X(i)\cap Y\ne\varnothing\},\\
\operatorname{film}(X,D,Y,f)
&=\sum_{s\in\operatorname{pouch}(X,D,Y)}
\prod_{i\in s}f(i).
\end{aligned}
\]

For each connected group of addresses in a member of `pouch`, `Ac.Table` chooses one address in that group whose support meets `Y`. Deleting that address leaves a member of `pouch X (D.erase i) (X i)`. Distinct groups choose distinct addresses. The source's `takePack` records the chosen addresses and their deleted groups, and `take_inj` reconstructs the original finite set from that record. Hence there is no summation over several possible choices of a representative.

Expanding the nonnegative product over all possible records gives `lookup`:

\[
\operatorname{film}(X,D,Y,f)
\leq
\prod_{i\in\operatorname{buds}(X,D,Y)}
\left(1+f(i)\operatorname{film}(X,D\setminus\{i\},X(i),f)\right).
\]

This argument preserves the weights of each actual finite set before enlarging the collection of records. [Injection and lookup][table]

Apply this recurrence to the function
`i ↦ f i * exp (a * coverNumber M (X i))`.
Strong induction over finite `D` supplies

\[
\begin{aligned}
&\operatorname{film}\!\left(
X,D\setminus\{i\},X(i),
j\mapsto f(j)\exp(a\operatorname{coverNumber}(M,X(j)))\right)\\
&\leq \exp(w\operatorname{coverNumber}(M,X(i))).
\end{aligned}
\]

Thus every factor in the recurrence satisfies

\[
\begin{aligned}
&1+f(i)\exp(a\operatorname{coverNumber}(M,X(i)))\\
&\quad\cdot
\operatorname{film}\!\left(
X,D\setminus\{i\},X(i),
j\mapsto f(j)\exp(a\operatorname{coverNumber}(M,X(j)))\right)\\
&\leq
1+f(i)\exp((a+w)\operatorname{coverNumber}(M,X(i)))\\
&\leq
\exp\!\left(f(i)\exp((a+w)\operatorname{coverNumber}(M,X(i)))\right).
\end{aligned}
\]

The last inequality applies the source's `Real.add_one_le_exp` to the displayed nonnegative argument. Multiplying and using the `Hit` hypothesis at every site of `Y` gives

\[
\begin{aligned}
&\operatorname{film}\!\left(
X,D,Y,i\mapsto f(i)\exp(a\operatorname{coverNumber}(M,X(i)))\right)\\
&\leq
\exp\!\left(
\sum_{i\in\operatorname{buds}(X,D,Y)}
f(i)\exp((a+w)\operatorname{coverNumber}(M,X(i)))\right)\\
&\leq\exp\!\left(Y.\mathrm{card}\,\gamma\right).
\end{aligned}
\]

The middle sum is bounded by the sum of the site bounds over `Y`; overlaps only add nonnegative terms. This is `demand`. [Demand][tree] · [Induction stepP][twigs]

The exact cover-size inequality `Corona.pays` is

\[
Y.\mathrm{card}
\leq\operatorname{coverNumber}(M,Y)(M+M+1)^4.
\]

The source's `box M` is a finite set in the integer cover and has cardinality exactly `(M+M+1)^4`. For a cover support `D`, `halo_size` bounds the torus halo by the image of `D ×ˢ box M` under `(x,v) ↦ x + wrap n v`; it uses image cardinality at most domain cardinality. A realizing cover then gives the displayed `pays` inequality. No injectivity of this torus image is needed. Therefore

\[
\begin{aligned}
Y.\mathrm{card}\,\gamma
&\leq
\operatorname{coverNumber}(M,Y)(M+M+1)^4\gamma\\
&\leq w\,\operatorname{coverNumber}(M,Y).
\end{aligned}
\]

This closes the strong induction and proves `all_price`. There is no period-dependent factor in this step. [Cover-size proof][fill]

### 3.2 Recover the rooted connected sum and the subtraction of one

Take `Y = {x}`. The preceding, sharper intermediate bound gives

\[
\operatorname{film}\!\left(
X,D,\{x\},
i\mapsto f(i)\exp(a\operatorname{coverNumber}(M,X(i)))\right)
\leq\exp(\gamma).
\]

For a connected finite set `s`, the source's `cover` lemma proves

\[
\operatorname{coverNumber}\!\left(M,\bigcup_{i\in s}X(i)\right)
\leq\sum_{i\in s}\operatorname{coverNumber}(M,X(i)).
\]

Its proof adds one intersecting support at a time along the connection relation and applies `Corona.meets_sum` at each insertion. Since `a ≥ 0`,

\[
\begin{aligned}
&\exp\!\left(
a\operatorname{coverNumber}\!\left(M,\bigcup_{i\in s}X(i)\right)\right)
\prod_{i\in s}f(i)\\
&\leq
\prod_{i\in s}
\left(f(i)\exp(a\operatorname{coverNumber}(M,X(i)))\right).
\end{aligned}
\]

Every connected `s` whose union contains `x` belongs to
`pouch X D {x}` whenever `s ⊆ D`. Its empty member has weight exactly `1`. Removing that member changes the bound from `exp γ` to `exp γ − 1`.

For any finite collection of such finite sets, take `D` to be the union of that collection. The same bound holds for its total rooted weight. `summable_of_sum_le` then produces the summable family and its sum at most `exp γ − 1`, proving the complete `forest_price` statement.

## 4. Apply the estimate to the complete polynomial gas

In `MergeProof/Vale.lean`, `K` is the existing polynomial gas activity indexed by `Box n`, `u` is a finite family of polynomial insertions indexed by `J`, and `X : J → Support n` gives their complete supports. The flag threshold is `t : ℝ`; `b : ℕ` is the cover radius, and `d,e,P,v : ℝ` are the two cover-exponent parameters and the two input prices in the displayed hypotheses.

The source uses the disjoint address type `FlowKind J n = Box n ⊕ J`. Its `bloom X` assigns the actual support to either kind of address. `pork K u` retains the corresponding complete polynomial. `Sealed X` requires a nonempty connected finite set of these addresses containing at least one gas address, with disjoint original gas supports and their complete flag data. `closure K u X t` sums the products of these polynomials with the exact flag test prescribed by `crow`.

Suppose

\[
\begin{gathered}
\operatorname{Towed}(w,\mathrm{Prod.fst},K,b,d+e,P),\\
\operatorname{Towed}(w,X,u,b,d+e,v),\\
\forall i:V,\quad w(i)>0,\qquad d\geq0,\\
(b+b+1)^4(P+v)\leq e.
\end{gathered}
\]

The respective `Towed` witnesses combine on the disjoint address type to a `Hit` bound of `P+v`, at exponent `d+e`. `all_prices` gives one nonnegative majorant, valid for every configuration, for each complete finite product. Its total source weight is at most the product of the original majorant prices.

Apply `forest_price` with its source parameters

\[
M=b,\qquad a=d,\qquad \gamma=P+v,\qquad w=e.
\]

The additional `Sealed` and flag requirements only restrict the nonnegative majorant sum. Grouping all addresses with the same exact output support and flag pair is `towing`; its proof uses absolute summability and preserves the same `Hit` bound. Therefore `branch` proves

\[
\boxed{
\operatorname{Towed}\!\left(
w,\mathrm{Prod.fst},\operatorname{closure}(K,u,X,t),
b,d,\exp(P+v)-1\right).
}
\]

The constant is obtained from the complete polynomial majorant; no coefficient cancellation enters it. [Product majorants][nil] · [Closure and branch][vale] · [Summable grouping][endow]

There is also an exact polynomial identity. If nonzero `K i U` has the stated nonempty flagged inventory `Sure i`, and nonzero `u j U` occurs only where `X j` is not healthy, then `allclosed` gives

\[
\boxed{
\begin{aligned}
&\operatorname{field}\!\left(
i\mapsto\operatorname{closure}(K,u,X,t,i,U),\
\operatorname{flags}(t,U)\right)\\
&=\operatorname{field}\!\left(
i\mapsto K(i,U),\operatorname{flags}(t,U)\right)
\prod_{j:J}(1+u(j,U)).
\end{aligned}}
\]

`recoil` and `allpoint` establish the underlying bijection between actual products and their connected groups. This is an equality in `Poly B` at every actual configuration `U`. [Exact product reassembly][click] · [Allclosed][vale]

## 5. The exponential source price in closeup

In `Garnish.lean`, `P : BudgetPoint`, `ψ : V → Response G n`, and `Response G n = Support n → Config G n → ℂ`. The weights are `w : V → ℝ`; `e,c : ℝ` are the cover exponent and the per-name bound. The variable `N : ℕ` below is this declaration's occupancy bound.

`Garnish P o ψ w e c` describes the complete local responses `ψ`. In particular, for each source name it gives a nonnegative support majorant whose weighted sum at cover exponent `e+1` is at most `c`, with that name physically inside every nonzero support.

By Section 2, `stock` gives

\[
\operatorname{Towed}\!\left(
w,\mathrm{Prod.snd},\operatorname{conviction}(\psi,B),
P.B,e,N\,\operatorname{siteFactor}(P.B)c\right)
\]

when `w` is strictly positive, `c ≥ 0`, and `Occupancy o N` holds. The source's `conviction ψ B` contains each singleton response together with its complete physical support. [Garnish and stock][garnish]

For `closeup`, the source uses `A : Rep G n`, `K : Box n → Config G n → Poly B`, `F : Config G n → Poly B`, and `H : Support n → Config G n → Poly B`. Its real parameters `S,W` are the exponent-source and gas prices, `C` is the final common price, `μ` is the weight-change exponent reserve, `z` is the connected-closure exponent reserve, and `a ≥ 0` is the price multiplier in `Repegs`. Its positive final weights are `w' : V → ℝ`.

The existing gas budget is `W`. Its response insertion budget is
`M * siteFactor A.p.B * c`, with `M` the occupancy parameter local to that declaration. Applying `branch` gives the exact new gas price

\[
\exp\!\left(W+M\,\operatorname{siteFactor}(A.p.B)c\right)-1,
\]

provided the available cover exponent difference `z` satisfies

\[
(A.p.B+A.p.B+1)^4
\left(W+M\,\operatorname{siteFactor}(A.p.B)c\right)\leq z.
\]

The local `closeup` exponent relation is `e = d + μ + z`. Its exponent source `H` is already priced at `d+μ`. The final weight change is the precise `Repegs` inequality

\[
\begin{gathered}
\forall i:B.\mathrm{Mode},\quad 2\leq i.\mathrm{val.card},\\
\forall p:\mathrm{Support}\,n,\quad i.\mathrm{val.image}(o)\subseteq p
\ \Longrightarrow\\
\operatorname{Poly.toll}(w',i)
\leq a\,\operatorname{Poly.toll}(w,i)
\exp\!\left(\mu\,\operatorname{coverNumber}(A.p.B,p)\right).
\end{gathered}
\]

`Towed.peg` then lowers the remaining cover exponent by `μ` and multiplies each bound by `a`. The two final prices are therefore

\[
aS,\qquad
a\left(\exp\!\left(W+M\,\operatorname{siteFactor}(A.p.B)c\right)-1\right).
\]

`closeup` assumes both are at most its target `C`. These are its two separate numerical inequalities; one does not replace the other. [Exact closeup statement and proof][close] · [Weight change][stretch]

The source equality is preserved through `reversal`:

\[
\begin{aligned}
&\operatorname{play}(A,B,K,F,U)\\
&=\operatorname{play}\!\left(
A,B,\operatorname{closure}(K,\operatorname{conviction}(\psi,B),
\mathrm{Prod.snd},A.p.\mathrm{threshold}),
F-\operatorname{kelp}(\psi,B),U\right).
\end{aligned}
\]

Its proof uses the full `allclosed` identity and the exact nilpotent exponential multiplication law. `plank` subsequently identifies the vacuum and every prescribed singleton from the actual pushed density, and retains every higher allowed source coefficient in `restore`. The singleton identification divides only by the actual `A.eval U`, whose nonvanishing is an explicit hypothesis. [Reversal][close] · [Exact restore identification][hens]

## 6. Why Duty.pre uses exactly one half of a cover exponent

Use the actual parameters of `MergeProof/Temper.lean`:
`A : RG.History G`; cutoff `N`; step `m < N`; period `p`; occupancy schedule `C : ℕ → ℕ`; and `d,t,u : ℝ`. Here `θ : Config G (A.S.side (m+1) p) → Poly B` is the complete fine source density; `I,J : V → ℝ` are the positive incoming and outgoing source weights; `o : V → Site (A.S.side (m+1) p)` gives the fine source positions. The local `s,r : V → ℝ` are the two singleton allowances, `δ : V → ℂ` is the constant singleton term, `F,L` are the prescribed fine singleton data, and `F',L'` are the prescribed coarse singleton data, with `L' : V → ℕ → Config G (A.S.side m p) → ℂ`. The same actual `D : GaugeDoor (A.rep N p (m+1)) (A.rep N p m)` occurs throughout the step. Its predicate `Duty A C m d t u` requires

\[
0<d\leq1,
\]

\[
100\leq(A.\mathrm{levels.budget}(m)).\mathrm{supportExponent},
\qquad
100\leq(A.\mathrm{levels.budget}(m+1)).\mathrm{supportExponent},
\]

\[
\begin{aligned}
&C(m)\operatorname{siteFactor}\!\left(
 (A.\mathrm{levels.budget}(m+1)).B\right)d+4d\\
&+\exp\!\left(
 C(m)\operatorname{siteFactor}\!\left(
 (A.\mathrm{levels.budget}(m+1)).B\right)d+4d\right)\\
&\qquad\cdot\left(
 C(m)\operatorname{siteFactor}\!\left(
 (A.\mathrm{levels.budget}(m+1)).B\right)d+4d\right)
\leq t,
\end{aligned}
\]

and both

\[
\begin{aligned}
&\left(
 (A.\mathrm{levels.budget}(m)).B+
 (A.\mathrm{levels.budget}(m)).B+1\right)^4\\
&\qquad\cdot\left(
u+C(m)\operatorname{siteFactor}\!\left(
 (A.\mathrm{levels.budget}(m)).B\right)d\right)
\leq\frac12,
\end{aligned}
\]

\[
\exp\!\left(
u+C(m)\operatorname{siteFactor}\!\left(
 (A.\mathrm{levels.budget}(m)).B\right)d\right)-1\leq1.
\]

These are three independent expenses: the finite source-input expansion, the connected-output cover reserve, and the connected-output magnitude. [Duty definition][temper]

### 6.1 Pay the initial weight reduction

`Duty.pre` starts with a `Served` family whose higher source price is `1`, at positive weights `I i` and exponent `w`, where

\[
(A.\mathrm{levels.budget}(m+1)).\mathrm{supportExponent}-4\leq w.
\]

For every allowed set `i` of at least two names,

\[
\begin{aligned}
\operatorname{Poly.toll}(j\mapsto dI(j),i)
&=d^{\,i.\mathrm{val.card}}\operatorname{Poly.toll}(I,i)\\
&\leq d\,\operatorname{Poly.toll}(I,i),
\end{aligned}
\]

because `0 < d ≤ 1` and `i.val.card ≥ 2 ≥ 1`. The source deliberately consumes the bound `d`. `slighter` and `Served.prune` therefore produce the same source density at weights `d*I`, exponent
`(A.levels.budget (m+1)).supportExponent − 4`, and price `d`.

The complete singleton sources stay present in `restore`. Their two separate hypotheses

\[
2I(i)s(i)\leq1,\qquad I(i)r(i)\leq1
\]

become

\[
2(dI(i))s(i)=d(2I(i)s(i))\leq d,
\qquad
(dI(i))r(i)=d(I(i)r(i))\leq d.
\]

These are exactly the singleton allowances passed to `Menu.stroke`. [Prune and Duty.pre proof][temper]

### 6.2 The finite source-input expansion

In `Menu.inventory`, the source's local

\[
T=N\,\operatorname{siteFactor}(R.p.B)t+4c'
\]

is the initial `Offer` price. The same declaration retains the full actual source density in its exact identity

\[
X(U)=\operatorname{Poly.pass}(\operatorname{Mach}(B,\nu))\,
\operatorname{Expense}(l,w,S,U).
\]

`Fruit.counts` replaces the original finite source family by its actual finite product family and gives the price `T + exp(T)T`. The numerical step is exact: with the source's local `p = ∑_{i∈X} w i`, `0 ≤ p ≤ d`,

\[
\begin{aligned}
\sum_{\varnothing\ne F\subseteq X}\prod_{i\in F}w(i)
&=\prod_{i\in X}(1+w(i))-1\\
&\leq\exp(p)-1\\
&\leq p\exp(p)\\
&\leq\exp(d)\,p.
\end{aligned}
\]

The penultimate inequality follows from
`1 − p ≤ exp(−p)` after multiplication by `exp p`. The local `d` in this calculation is the initial `Offer` bound in `Fruit.lean`; it is not the weight-reduction parameter of `Duty`. Section 6's expanded copper inequality uses these exact substitutions:

| Parameter local to `inventory` | Argument supplied from `Duty.pre` |
|---|---|
| Fine-site occupancy `N` | `C m` |
| Singleton allowance `t` | `d` |
| Higher-source price `c'` | `d` |
| Fine representation `R` | `A.rep N p (m+1)` |

Equivalently, the local `Menu.stroke` expression `m * siteFactor R.p.B * c' + 4*q` uses its own `m = C m`, `c' = d` and `q = d`; these are substitutions between separately scoped declarations. The coefficient `4q` is supplied by the source decomposition in `inventory` through `drydock`; its separate decomposition estimate remains an imported step in this note. [Inventory][plaza] · [Finite product expense][fruit]

### 6.3 The output exponent arithmetic

The `Volant` hypothesis passed to `Duty.pre` has the complete type

\[
\begin{aligned}
&\operatorname{Volant}\!\left(
A.\mathrm{levels.clock.op}(m,p),D,C(m),
(A.\mathrm{levels.budget}(m+1)).\mathrm{supportExponent}-4,\right.\\
&\hspace{35mm}\left.
t,\ 
(A.\mathrm{levels.budget}(m)).\mathrm{supportExponent}+\tfrac12,\
(A.\mathrm{levels.budget}(m)).\mathrm{supportExponent}+1,\
1,\ u\right).
\end{aligned}
\]

Its `Canopy` output bounds the exponent source at exponent
`(A.levels.budget m).supportExponent + 1/2` and price `1`, and the gas source at exponent
`(A.levels.budget m).supportExponent + 1` and price `u`.

The difference of these two exponents is exactly

\[
\left((A.\mathrm{levels.budget}(m)).\mathrm{supportExponent}+1\right)
-\left((A.\mathrm{levels.budget}(m)).\mathrm{supportExponent}
+\frac12\right)
=\frac12.
\]

After the transported singleton response has cost
`C(m) * siteFactor (A.levels.budget m).B * d`, the first `Duty.stakes` inequality is precisely `branch`'s requirement with this available `1/2`. Its conclusion has price

\[
\exp\!\left(
u+C(m)\operatorname{siteFactor}\!\left(
(A.\mathrm{levels.budget}(m)).B\right)d\right)-1\leq1.
\]

The final hypothesis `Repegs` spends the other explicitly reserved `1/2` while changing weights from `i ↦ d*I i` to `J`:

\[
\begin{aligned}
&\forall i:B.\mathrm{Mode},\quad2\leq i.\mathrm{val.card},\\
&\forall P:\mathrm{Support}(A.S.\mathrm{side}(m,p)),\quad
i.\mathrm{val.image}\!\left(
(A.\mathrm{levels.clock.op}(m,p)).\mathrm{ratio.parent}\circ o\right)
\subseteq P\\
&\Longrightarrow\
\operatorname{Poly.toll}(J,i)
\leq\operatorname{Poly.toll}(j\mapsto dI(j),i)\,
\exp\!\left(
\frac12\,\operatorname{coverNumber}\!\left(
(A.\mathrm{levels.budget}(m)).B,P\right)\right).
\end{aligned}
\]

Both final higher-source budgets are therefore exactly bounded by `1` at exponent
`(A.levels.budget m).supportExponent`. The literal conclusion is

\[
\boxed{
\begin{aligned}
&\operatorname{Served}\!\left(
A.\mathrm{rep}(N,p,m),\
F',\
i\mapsto\operatorname{profile}\!\left(
(A.\mathrm{rep}(N,p,m)).\mathrm{activities},L'(i)\right),\right.\\
&\quad
(A.\mathrm{levels.clock.op}(m,p)).\mathrm{push}
\left((A.\mathrm{rep}(N,p,m+1)).\mathrm{beta},\theta\right),\\
&\quad\left.
(A.\mathrm{levels.clock.op}(m,p)).\mathrm{ratio.parent}\circ o,\
J,\
(A.\mathrm{levels.budget}(m)).\mathrm{supportExponent},\
1\right).
\end{aligned}}
\]

Every configuration is retained. The remaining hypotheses of `Duty.pre` include both occupancy bounds, the given `Tale` for every named singleton, the exact pushed singleton-coefficient identity, and domination of `L'`. `A.Selected` supplies the actual high and low `Lawful` representations; `transition_mass` supplies the actual kernel; `Tour.bright` supplies nonvanishing of the actual low density. The numerical calculation above does not replace any of those hypotheses. [Complete theorem][temper] · [Menu.stroke][copse]

## 7. Quantifier and normalization checks

| Bound or equality | Exact scope |
|---|---|
| `root_hit` | Every finite native torus; arbitrary abstract address type; every source name counted in `Occupancy`; `f ≥ 0`, `c ≥ 0`, the stated support anchor and rooted summability. The exponent `a` is any real number. Its constant depends on `M,μ,c`, not the period. |
| `forest_price` | Every site and arbitrary distinct-address finite subsets; full native connected-cover exponent; the finite-set majorant is summable. Its constant is `exp γ − 1` under the exact cover-reserve inequality. |
| `all_prices` | One complete source-coefficient majorant before varying `U`. It bounds the full finite polynomial product. |
| `allclosed` | Exact equality of complete polynomial gases at each actual configuration, with the original flags and full support tests. |
| `Towed.peg` | Each allowed source set of at least two names, with its complete physical support; exact weight inequality for that same set. It requires no replacement of the source family. |
| `Duty.pre` | A fixed actual step `m < N` and period `p`, every finite source-name type and its supplied `Census`, both occupancy bounds, the same actual door `D` and complete pushed density. |
| Iterating `Duty.pre` | Requires its actual physical `Volant` supplier and source `Tale` hypotheses at every step. The scalar inequalities alone do not construct those data. |

The resulting budget has no division by the number of sites and no factorial inserted into the distinct-address sum. The factorials in `Poly.pass` and in the separate repeated-address logarithmic series are retained in their actual definitions.

## 8. The deeper physical estimate still needed

The exact source construction supplying `Volant` is

| Consumer | Actual source supplier |
|---|---|
| `Duty.pre` | `Menu.stroke` with the same `Volant`, door, density and singleton data |
| `Menu.stroke` | `inventory`, `Volant.reserves` and `closeup` |
| `Volant.reserves` for the physical selected run | `Many.ripe` in `MergeProof/Tanger.lean` |
| The actual polynomial output `Canopy` | `Photo.shade` applied to `Many.usable` and `crowd2` |
| Exponent-source majorant | `Palette.fair` and `Palette.lucent` |
| Actual gas/source equality | `Photo.Usable.closed` and `Photo.scored` |
| Physical inserted molecule bound | `Palette.act_norm` using `Team.tip` |
| Sector integral in `Team.tip` | `Cash.every` and `Cash.statements` from the same actual `Cash` |

The physical sector-integral estimate has now been traced one level deeper. Use the separate local variables of `Weaving.lean`: `c,f,L : Side`, `P : Teller G`, `W,x,μ,C : ℝ`, `S : StepData c f`, `T : Tube G S`, `F : Forest S.ratio`, `R : Target G P`, `o : Target.Order G W`, and `I : Rep G f`. Here `H : Cash W x μ L R o C T I` is the same physical input certificate, `X : Coat T F` satisfies `X.x = x`, `X.width = o.K`, and `X.manifest`, `k : Finset ℕ` is the retained finite label set in `body`, and `p : Molecule S` is the complete finite set of factors. The source's `Cash.statements` reads

\[
\begin{aligned}
&\int_{(Y,z)\in F.\mathrm{Slice}\,G\times\mathrm{Air}\,f\,G}
\left\|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right\|\\
&\hspace{24mm}d\left((F.\mathrm{order}\,G)\times X.\mathrm{dice}\right)(Y,z)
\leq\prod_{i\in p}H.\mathrm{text}(i).
\end{aligned}
\]

The proof retains the entire `F.Slice G × Air f G` integral. The actual `F.order G` and `X.dice` are probability measures. `Cash.integrated` obtains integrability from the actual intake and shell-access data, measurability of `body`, and `Cash.every`; `Poll.sounded` supplies measurability of the catastrophe event. These are the hypotheses used to integrate the displayed majorant. [Sector order][cut] · [Actual dice][response]

The two estimates it uses are

\[
\left|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right|
\leq\prod_{i\in p}H.\mathrm{fair}(i),
\]

and

\[
\begin{gathered}
X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))
\ne0\\
\Longrightarrow\
z\in X.\mathrm{catastrophe}
\left(o.\xi,I.\mathrm{beta},\operatorname{blaze}(p)\right),\\
X.\mathrm{dice.real}\!\left(
X.\mathrm{catastrophe}(o.\xi,I.\mathrm{beta},\operatorname{blaze}(p))\right)
\leq H.\mathrm{alarms}^{\,\operatorname{blaze}(p).\mathrm{card}}.
\end{gathered}
\]

Integrating the constant bound restricted to that exact event gives

\[
\begin{aligned}
&\int_{(Y,z)\in F.\mathrm{Slice}\,G\times\mathrm{Air}\,f\,G}
\left\|X.\mathrm{body}(I,R.\mathrm{table},W,o.a,k,R.\mathrm{halo},p,(Y,z))\right\|
\,d\left((F.\mathrm{order}\,G)\times X.\mathrm{dice}\right)(Y,z)\\
&\leq
H.\mathrm{alarms}^{\,\operatorname{blaze}(p).\mathrm{card}}
\prod_{i\in p}H.\mathrm{fair}(i)\\
&=\prod_{i\in p}H.\mathrm{text}(i).
\end{aligned}
\]

The last equality is `Cash.combined`. This is an elementary, exact integration argument once `Cash.quotes` is supplied. Its hard input is the joint probability estimate for every finite warning set, together with the bounds on actual forced gas, path remainder and packet factors in the same configuration. `Cash.circulates` obtains these from `Target.Invoices.vapors`. The proof of the producer `Target.issue` and the estimates furnishing `vapors` are the next physical analytic frontier; reading that existential contract is not a proof of it. [Cash integral proof][weaving] · [Cash and circulates][batch] · [Invoices and issue][issue]

There is a second independent analytic frontier inside `Palette.lucent`: the repeated-address Mayer logarithmic estimate `log_hit_tail`. Its exact tail bound is

\[
\gamma q^m(1-q)^{-1},
\]

under the source's complete `Ready` and `Tests` conditions. `lucent` uses its `m=0` case to obtain
`pledgeA L Q μ x B j k * (1 − sailUp Q L x)⁻¹`. The connected finite-set argument of Sections 3–4 does not establish this repeated-address logarithmic theorem. [Lucent][dreams] · [Logarithmic tail][clusters]

This identifies the next work concretely: reconstruct the production of the joint catastrophe and packet estimates in `Invoices.vapors`, then the corresponding repeating-log majorant, while keeping the physical sector measure and every source insertion fixed.

## Source record

`connected_source_registry.json` records exact declaration tokens and whole-file SHA256 values. `connected_source_registry_check.json` records comparison with the pinned committee package and original archive. The checker does not run Lean, authenticate Git history, or verify semantic supplier edges. “Proof body read” records direct source inspection only; the reconstruction and remaining imported estimates are distinguished above.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
[accent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Accent.lean
[weight]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Marker/Weight.lean
[nil]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/GRID_APPROXIMATION/Nil.lean
[truncated]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Marker/Truncated.lean
[root]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extra/MULTISOURCE_BOUNDS/Root.lean
[fit]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Corona/Fit.lean
[twigs]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Twigs.lean
[nodes]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ac/Nodes.lean
[table]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ac/Table.lean
[tree]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Ac/Tree.lean
[fill]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Corona/Fill.lean
[vale]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Vale.lean
[endow]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Endow.lean
[click]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Click.lean
[garnish]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Garnish.lean
[close]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Close.lean
[stretch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Stretch.lean
[hens]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Hens.lean
[temper]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Temper.lean
[plaza]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Plaza.lean
[fruit]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Fruit.lean
[copse]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Copse.lean
[weaving]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Weaving.lean
[batch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Batch.lean
[issue]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean
[dreams]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/MergeProof/Dreams.lean
[clusters]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Clusters.lean
[cut]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Tree/Cut.lean
[response]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/ResponsePrice.lean
