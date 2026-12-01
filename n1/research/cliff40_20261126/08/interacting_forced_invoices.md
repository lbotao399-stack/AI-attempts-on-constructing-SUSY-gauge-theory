# Moving-Gaussian local responses and correlated forced invoices

26 November 2026 (Asia/Shanghai). Task `cliff40-08`, Issue #142;
parent #117; Wilson–Majorana; unchanged gate C15. Human operator:
Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root/forced142`.
Input main: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.

## Inherited notation and exact scope

The notation is that of W5's `fermion/connected_majorana_log.md`
at `8014eea95b68db9e201be6f1b2e8929e86e68a15`, and PR133's
`conditional_measure/odd_ratio_and_complex_tube.md` and
`determinant_gauge/local_pfaffian_reweight_and_invoice.md` at
`a901387556ac578738baa8c5e0c5360bcc865656`.
In particular, $C_f,C_c,\lambda,\chi,\eta,J,F,Q,L,M,S,\Gamma,h,
\alpha,\varepsilon,q,W,H$ keep their roles there: the full charge
conjugations, fine and retained Majorana fields, complete original
source family, its rows, the centered raw block at the actual odd
ratio, the fluctuation operator and covariance, the Gram and field
radii, the original support exponent, the complete interaction
budget, its tree ratio, the interaction and a marked interaction
variation. The connected expectation superscript T is W5 (11).

Here $M=D+Q^TQ$, $S=(C_fM)^{-1}$. A bare input has $D=D_W$;
an effective input retains its actual $D$. The parameter $t$
specifies a differentiable path of actual gauge inputs, at fixed
block geometry, mass and physical source radii. No new field,
normalization, norm or abbreviation for the complete source
polynomial is introduced. Every displayed coefficient sum uses the
original support $X(I,K)$ and source weight $|\eta_K|_{\rm src}$
of W5 (5), including retained-field tags and all commuting sources.

**New proved implication.** A single localized moving quadratic
form, together with the complete interaction/source variation, has a
volume-independent total connected response. The quadratic-form
contribution to the normalized interacting expectation starts with
one interaction occurrence, and therefore carries an additional
factor $q$. This supplies an interacting complete-source extension
of the previous bare local multiplier, with the original common
Gaussian warning event unchanged. The path must satisfy the stated
gap, covariance and complete coefficient inequalities at every $t$.
In particular, a small-field gap at the endpoints alone does not
supply a bound through a rough-field excursion.

The result is an amplitude invoice. The exact chart factorization,
actual gauge locality of each resulting activity, symmetry transport,
and admission of the physical trajectory remain separate obligations.
Neither #142 nor C15 is claimed complete.

## 1. Complete the physical Gaussian before testing smallness

The full fine-field shift at the actual fixed odd ratio is

\[
S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)
=\sqrt L\,M^{-1}Q^T\chi-M^{-1}C_f^{-1}F^T\eta.
\tag{1a}
\]

This uses $C_f^{-1}Q^TC_c=Q^T$, the spin-scalar block convention
of the pinned physical identity. The complete Gaussian integral is

\[
\begin{aligned}
&\int d_{C_f}\lambda\,K(\chi,\lambda;U)
 e^{-\lambda^TC_fD\lambda/2+\eta^TF\lambda-W(U,\lambda;\eta,J)}
\\
&=L^{-6V_c}\frac{\operatorname{Pf}(C_fM)}{\operatorname{Pf}(C_f)}
 e^{-L\chi^TC_c\chi/2-\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)^TS\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)/2}
 \left\langle e^{-W(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J)}\right\rangle_M .
\end{aligned}
\tag{1}
\]

Every Gaussian source term is retained. Expanding its exponent gives

\[
\begin{aligned}
-\frac L2\chi^TC_c\chi-\frac12\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)^TS\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)
={}&-\frac L2\chi^TC_c(1-QM^{-1}Q^T)\chi
\\
&+\sqrt L\,\eta^TFM^{-1}Q^T\chi
-\frac12\eta^TFM^{-1}C_f^{-1}F^T\eta.
\end{aligned}
\tag{1b}
\]

This is exactly PR133's physical identity (7), including its
oriented scalar $L^{-6V_c}$, its retained quadratic matrix,
all mixed legs and every coincident contact. No source radius or
normalization is changed.

Apply W5's small-interaction theorem only to

\[
W(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J).
\tag{2}
\]

At every point of the gauge path require common full-index Gram
and weighted covariance bounds, and the following test at the
original prescribed radii:

\[
\begin{aligned}
&\sum_{p,q\ge0}h^p\max_x
 \sum_{\substack{|I|=p,\ |K|=q\\x\in X(I,K)}}
 \left|W(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J)_{I,K}\right|
 |\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))}
 \le\varepsilon,
\\
&h>\Gamma,\qquad
 q=\frac{4\varepsilon\|S\|_{1,\alpha}}{h(h-\Gamma)}<1.
\end{aligned}
\tag{3}
\]

The second line uses the existing W5 tree ratio; the first line
retains the original degree-summation index. The same numerical
upper bounds are required along the whole path. The complete
shifted interaction in (3), not just its source-free part, is
tested. For $W=0$, $\varepsilon=q=0$ at arbitrary original
finite source radii. Thus the exact Gaussian coupling does not
artificially empty the free admitted class.

The rejected approach was to put
$-\sqrt L\,\lambda^TQ^TC_c\chi+\lambda^TF^T\eta$ into the
small interaction. Here is its exact free failure when the original
internal and retained radii are both $h$. At a flat ratio-$L$
block, one retained spin/color component has $L^4$ distinct fine
endpoints, each coefficient having absolute value $L^{-3/2}$.
Consequently

\[
\varepsilon\ge L^4 L^{-3/2}h^2=L^{5/2}h^2.
\]

For the massless flat bare operator, $\|M\|\le9$.
The covariance is antisymmetric, so its absolute row and column
maxima agree, and

\[
\|S\|_{1,\alpha}\ge\|S\|_{\rm op}
=\|M^{-1}\|_{\rm op}\ge\frac1{\|M\|_{\rm op}}\ge\frac19.
\]

The putative small-interaction ratio would therefore satisfy

\[
q\ge\frac49L^{5/2}\frac h{h-\Gamma}
>\frac49L^{5/2}\ge4\sqrt3>1 \qquad(L\ge3).
\tag{3a}
\]

If the original retained radius is different, its explicit ratio
to $h$ multiplies this lower bound; no claim of impossibility at
all radii is made. No radius is changed here. Completing the square
as in (1)--(3) removes this unnecessary obstruction while retaining
the entire Gaussian and source polynomial. The uncompleted identity
is used only as an independent finite algebra control.

## 2. The exact moving-Gaussian identity

First display the source-free formula, with exactly the same
calculation applying to the complete shifted polynomial (2). Differentiation
of the original normalized Berezin integral gives

\[
\begin{aligned}
\frac d{dt}\langle e^{-W}\rangle_M
={}&-\left\langle e^{-W}
 \left(\frac d{dt}W+\frac12\lambda^TC_f\frac d{dt}M\lambda\right)
 \right\rangle_M
\\
&-\frac12\operatorname{Tr}\left(M^{-1}\frac d{dt}M\right)
                  \langle e^{-W}\rangle_M.
\end{aligned}
\tag{4}
\]

The free quadratic expectation has the sign

\[
\begin{aligned}
\left\langle\frac12\lambda^TC_f\frac d{dt}M\lambda\right\rangle_M
&=\frac12\sum_{i,j}
       \left(C_f\frac d{dt}M\right)_{ij}S_{ij}
\\
&=-\frac12\sum_{i,j}
       \left(C_f\frac d{dt}M\right)_{ij}S_{ji}
\\
&=-\frac12\operatorname{Tr}\left(M^{-1}\frac d{dt}M\right).
\end{aligned}
\tag{5}
\]

Consequently

\[
\begin{aligned}
\frac d{dt}\log\langle e^{-W}\rangle_M
={}&-\frac{\left\langle e^{-W}\frac d{dt}W\right\rangle_M}
                {\langle e^{-W}\rangle_M}
\\
&-\frac{\left\langle e^{-W}
          \frac12\lambda^TC_f\frac d{dt}M\lambda\right\rangle_M}
                {\langle e^{-W}\rangle_M}
 +\left\langle\frac12\lambda^TC_f\frac d{dt}M\lambda\right\rangle_M.
\end{aligned}
\tag{6}
\]

The last term is the covariance-normalization response. It is
essential even when the coefficients of $W$ are independent of
the gauge field. Combining it with the derivative of the *retained*
Pfaffian produces

\[
\begin{aligned}
&\frac d{dt}\log\left[
  \operatorname{Pf}(C_fM)\langle e^{-W}\rangle_M\right]
\\
&\quad=-\frac{\left\langle e^{-W}
       \left(\frac d{dt}W+\frac12\lambda^TC_f\frac d{dt}M\lambda\right)
                         \right\rangle_M}
                    {\langle e^{-W}\rangle_M}.
\end{aligned}
\tag{7}
\]

Equations (4)--(7) apply to the complete shifted polynomial
(2). Its total derivative is expanded by the left Grassmann chain
rule as

\[
\begin{aligned}
\frac d{dt}W(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J)
={}&(\partial_tW)(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J)
\\
&+\sum_i\left[
 -SC_f(\partial_tM)S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)
 +S\left(\sqrt L\,(\partial_tQ)^TC_c\chi
                     -(\partial_tF)^T\eta\right)\right]_i
 (\partial_{\lambda_i}^{\,L}W)(U,\lambda+S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right);\eta,J).
\end{aligned}
\tag{8}
\]

Here the first derivative differentiates the original gauge
coefficients at fixed fine-field argument. The odd shifted-leg
derivative is placed **before** the left Grassmann derivative.
That order follows by differentiating each original monomial;
moving the odd variation past its preceding generators gives
exactly the sign in the left derivative.

The exact Gaussian source-log derivative outside the expectation is

\[
\begin{aligned}
\frac d{dt}\left[-\frac12\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)^TS\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)\right]
={}&-\frac12
 \left(\sqrt L\,(\partial_tQ)^TC_c\chi
                       -(\partial_tF)^T\eta\right)^TS\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)
\\
&+\frac12\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)^TSC_f(\partial_tM)S\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)
\\
&-\frac12\left(\sqrt L\,Q^TC_c\chi-F^T\eta\right)^TS
 \left(\sqrt L\,(\partial_tQ)^TC_c\chi
                       -(\partial_tF)^T\eta\right).
\end{aligned}
\tag{8a}
\]

Indeed $S=(C_fM)^{-1}$ gives
$\partial_tS=-SC_f(\partial_tM)S$; the ordinary product rule
then gives the three displayed terms without reordering any
odd factor. The pure term $-L\chi^TC_c\chi/2$ is fixed along
the gauge path. Its derivative is zero, and it remains in (1).
Equations (8) and (8a) retain the full derivatives of $M^{-1}$,
$Q$, every original source row and every Gaussian contact.

## 3. Root at the unique mark: no extensive volume factor

For any complete marked variation $H$, the coefficient of that
variation in the connected exponential is

\[
-\sum_{n\ge0}\frac{(-1)^n}{n!}
       \langle H;\underbrace{W;\ldots;W}_{n}\rangle_M^{\rm T}.
\tag{9}
\]

In this paragraph each $W$ slot can equally be the full shifted polynomial
(2). The $H$ slot is fixed as the root occurrence. For $n+1$
labelled vertices the W5 child-factorial identity reads

\[
\sum_{\substack{T\ {\rm tree}\\{\rm root}=H}}
 \prod_v c_v!
 =n!\,\frac1{n+1}\binom{2n}{n}.
\tag{10}
\]

At the root sum all its coefficients once; at each of the other
$n$ vertices use the rooted input bound (3). Each edge consumes
$\|S\|_{1,\alpha}/[h(h-\Gamma)]$. Inserting (10) and canceling
the $n!$ in (9), the complete absolute coefficient sum is at most

\[
\begin{aligned}
&\frac1{n+1}\binom{2n}{n}
 \left[\frac{\varepsilon\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^n
\\
&\qquad\times
 \sum_{p,q\ge0}\sum_{\substack{|I|=p\\|K|=q}}
 h^p|H_{I,K}|\,|\eta_K|_{\rm src}
                         e^{\alpha\tau(X(I,K))}.
\end{aligned}
\tag{11}
\]

All connecting paths of W5 (16) can be retained in this sum. Their
weights are paid by the covariance row sums. A total localized
insertion is being bounded here; it is not silently replaced by a
spatial rooted maximum times the full volume. The Catalan bound

\[
\frac1{n+1}\binom{2n}{n}\le4^n
\]

and the exact geometric sums imply

\[
\begin{aligned}
\sum_{n\ge0}\left|\frac1{n!}\langle H;W;\ldots;W\rangle_M^{\rm T}\right|_{\rm src}
&\le\frac1{1-q}
 \sum_{p,q\ge0}\sum_{\substack{|I|=p\\|K|=q}}
 h^p|H_{I,K}|\,|\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))},
\\
\sum_{n\ge1}\left|\frac1{n!}\langle H;W;\ldots;W\rangle_M^{\rm T}\right|_{\rm src}
&\le\frac q{1-q}
 \sum_{p,q\ge0}\sum_{\substack{|I|=p\\|K|=q}}
 h^p|H_{I,K}|\,|\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))}.
\end{aligned}
\tag{12}
\]

The norm on the left is just the original complete coefficient norm
after the internal fields have been integrated; its degree weights
are unchanged. There is no factor counting Grassmann generators.
For a mark with no internal fields only the $n=0$ term survives,
as the tree formula itself shows.

The difference between the two lines of (12) is the relevant gain:
the $n=0$ quadratic mark in (6) cancels exactly against its free
expectation (5). It is not estimated twice. Therefore (6) gives

\[
\begin{aligned}
\left|\frac d{dt}\log\langle e^{-W}\rangle_M\right|_{\rm src}
\le{}&\frac1{1-q}
 \sum_{p,q\ge0}\sum_{\substack{|I|=p\\|K|=q}}
 h^p\left|\left(\frac d{dt}W\right)_{I,K}\right|
 |\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))}
\\
&+\frac q{1-q}
 \sum_{p,q\ge0}\sum_{\substack{|I|=p\\|K|=q}}
 h^p\left|\left(\frac12\lambda^TC_f\frac d{dt}M\lambda\right)_{I,K}\right|
 |\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))}.
\end{aligned}
\tag{13}
\]

For (2), replace every interaction occurrence by the shifted
polynomial, the first derivative on the right by the complete
chain-rule expression (8), and use its admitted budget (3). The
quadratic mark still has zero external degree. Equations (11)--(13)
also hold with the complete connected-support weight from their
tree construction before discarding that weight for the value bound.
Actual gauge locality of those coefficients requires the independent
local coefficient representation; endpoint support alone cannot
supply it.

For $q\le1/2$, the two coefficients in (13) are at most $2$
and $2q$, respectively. The moving-covariance interaction cost vanishes at $W=0$
even with the complete external fields retained. The nonzero
Gaussian response in that case is exactly (8a).

## 4. Explicit bare local variation and effective-input admission

The source-free covariance derivative is

\[
\frac d{dt}S=-S C_f\frac d{dt}M S.
\tag{14}
\]

It generally has entries far from the changed link. Formula (13)
sums these responses through the connected expansion and its
weighted covariance row; it never declares them finitely supported.

For a bare compact link variation
$U_e(t)=\exp(t\,\mathrm{colorMat}(A_e))U_e$, keep the source's
$\|\mathrm{ad}A_e\|\le2\|A_e\|$. A Wilson hop has the two
original rank-two spin projectors. Since
$\|P_{\mu,\pm}\|_F=\sqrt2$ and
$\|\partial_t R_e\|_F\le2\sqrt2\|A_e\|$, each of the two
twelve-by-twelve site blocks has Frobenius norm at most
$4\|A_e\|$, and entrywise absolute sum at most
$12\cdot4\|A_e\|=48\|A_e\|$. The antisymmetric quadratic
coefficient sum divides their combined sum by two. Its price is
therefore at most $48h^2e^\alpha\|A_e\|$.

For the actual ratio-$L$ raw block,
$\|Q_{Xy}\|\le L^{-2}$ and
$\|\partial_tQ_{Xy}\|\le2L^{-2}\|A_e\|$.
Every shortest path visits a specified oriented link at most once.
The actual path average is convex, and the thermal signs have
modulus one. For the affected cell,

\[
\begin{aligned}
\left\|\partial_t(Q^TQ)_{yz}\right\|
&\le \|\partial_tQ_{Xy}\|\|Q_{Xz}\|
       +\|Q_{Xy}\|\|\partial_tQ_{Xz}\|
\\
&\le4L^{-4}\|A_e\|.
\end{aligned}
\]

Its twelve-by-twelve entrywise sum is at most
$12\sqrt{12}\cdot4L^{-4}\|A_e\|\le192L^{-4}\|A_e\|$.
There are $L^8$ pairs $y,z$, and the antisymmetric coefficient
sum again divides by two. Retain the entire cell as the actual
gauge-read support. It has a spanning tree of $L^4-1$ links.
Consequently

\[
\sum_Ih^2
 \left|\left(\frac12\lambda^TC_f\partial_tM\lambda\right)_I\right|
 e^{\alpha\tau(X(I))}
\le h^2\left[48e^\alpha
       +96L^4e^{\alpha(L^4-1)}\right]\|A_e\|.
\tag{15}
\]

For several changed links sum the right side over those links;
overlaps only lower the price. This is deliberately a full-support
bound. Replacing $L^4-1$ by an endpoint distance while the
coefficient reads the whole cell would not establish the same claim.

For a later effective $D$, the corresponding test is the *displayed
complete total coefficient sum* on the right of (13), with its
actual gauge-read/source supports. It must remain bounded per
changed link along every relevant path; the bare finite-range
argument (15) is not transferred automatically. The same requirement
applies to (8), including the original source radii. These are
operator/interaction input tests, not assumed output rare-event
estimates.

At bare ratio three, $|m|\le1/108$, the earlier exact Pfaffian
comparison is retained:

\[
\left|\log\frac{\operatorname{Pf}(C_fM(U'))}
                    {\operatorname{Pf}(C_fM(U))}\right|
\le(4|\Lambda|+12|C(\Lambda)|)\log973.
\tag{16}
\]

For the complete physical block ratio, integrate (13) with
the shifted interaction (2), add the full Gaussian derivative (8a),
and retain the scalar Pfaffian response. At a bare step one may
use (16); at an effective step use its actual response

\[
\frac12\int_0^1
\left|\operatorname{Tr}\left(M(t)^{-1}\partial_tM(t)\right)\right|dt.
\tag{17}
\]

The complete explicit combined input inequality is (23) below.
It includes the coefficient sums of (8), (8a) and the covariance
mark, rather than suppressing them in a new norm or cost symbol.
For general odd $L$, the bare version of (16) replaces $973$
by $1+9L^3(L^2-1)/2$, exactly as in PR133. A nonlocal effective
$D$ does not inherit that bare finite-rank comparison.

The coefficient sums of (8a) retain the true source-leg tails.
They require actual volume-uniform weighted row/column and source
transport bounds; a bound on $\|M^{-1}\|_{\rm op}$ alone does
not bound the complete sum over all retained and source indices.
The right side of (23) is an explicit admission test for those
actual sums, not an assertion that they have been paid.

There is also a direct volume-independent *value* bound for that
Gaussian source part, without requiring its free source exponent to
be small. Antisymmetry gives equal absolute row/column maxima for
$S$. Expanding the three terms of (8a), taking the complete source
coefficient norm, and summing the two outer covariance legs yields

\[
\begin{aligned}
&\left|\partial_t\!\left[
 -\frac12(\sqrt LQ^TC_c\chi-F^T\eta)^T
          S(\sqrt LQ^TC_c\chi-F^T\eta)\right]\right|_{\rm src}
\\
&\le \|S\|_{1,0}
 \sup_i|(\sqrt LQ^TC_c\chi-F^T\eta)_i|_{\rm src}
 \sum_i|(\sqrt L(\partial_tQ)^TC_c\chi-(\partial_tF)^T\eta)_i|_{\rm src}
\\
&\quad+\frac12\|S\|_{1,0}^2
 \left[\sup_i|(\sqrt LQ^TC_c\chi-F^T\eta)_i|_{\rm src}\right]^2
 \sum_{i,j}|(C_f\partial_tM)_{ij}|.
\end{aligned}
\tag{17a}
\]

For example, each first/third term is bounded by one half of the
first line on the right; each row sum of its undifferentiated
covariance is at most $\|S\|_{1,0}$. In the middle term, sum the
left and right external indices first. The resulting product of
two row/column sums is at most $\|S\|_{1,0}^2$, leaving the full
displayed sum of $|(C_f\partial_tM)_{ij}|$.
This proves (17a) at the *original* source radii.

For a bare local link variation, $\partial_tQ$ is confined to
the affected cell and (15) supplies the quadratic-mark total.
The original source rows must additionally supply their actual
displayed supremum and $\partial_tF$ sum. At an effective step
both these source-leg sums and the full quadratic-mark sum are
explicit admission inputs. Weighted gauge-support or ordered-jet
versions are not inferred from the value inequality (17a).

For a concrete nonempty free input take the original complete local
source dictionary $F=I$, and retain all its source radii. The
spin charge conjugation is a signed permutation and every adjoint
rotation has absolute row sum at most $\sqrt3$. Thus

\[
\begin{aligned}
\sup_i|(\sqrt LQ^TC_c\chi-\eta)_i|_{\rm src}
&\le \sqrt3L^{-3/2}\max_i|\chi_i|_{\rm src}
                         +\sup_i|\eta_i|_{\rm src},\\
\sum_i|(\sqrt L(\partial_tQ)^TC_c\chi)_i|_{\rm src}
&\le24\sqrt3L^{5/2}\max_i|\chi_i|_{\rm src}\|A_e\|,\\
\sum_{i,j}|(C_f\partial_tM)_{ij}|
&\le(96+192L^4)\|A_e\|.
\end{aligned}
\tag{17b}
\]

The middle count is $12L^4$ fine components, each derivative
row having absolute sum at most $2\sqrt3L^{-2}\|A_e\|$,
times the physical $\sqrt L$; the last inequality is twice
(15) at $\alpha=0$ after removing its $h^2$.
Inserting the three inequalities in (17a) gives, in full,

\[
\begin{aligned}
&\left|\partial_t\!\left[
 -\frac12(\sqrt LQ^TC_c\chi-\eta)^T
               S(\sqrt LQ^TC_c\chi-\eta)\right]\right|_{\rm src}\\
&\le\Bigg[
24\sqrt3L^{5/2}\|S\|_{1,0}\max_i|\chi_i|_{\rm src}
 \left(\sqrt3L^{-3/2}\max_i|\chi_i|_{\rm src}
                         +\sup_i|\eta_i|_{\rm src}\right)\\
&\qquad+\frac{96+192L^4}{2}\|S\|_{1,0}^2
 \left(\sqrt3L^{-3/2}\max_i|\chi_i|_{\rm src}
                         +\sup_i|\eta_i|_{\rm src}\right)^2
\Bigg]\|A_e\|.
\end{aligned}
\tag{17c}
\]

For completeness the original bare row argument works at every
declared odd ratio with its actual bare gap $\gamma>0$. The Wilson
hops have total block-row/column price eight and range one; the
raw $Q^TQ$ has total price one and range at most $4(L-1)$.
Conjugation by the exponential of twice $\alpha$ times a
one-Lipschitz site function changes $M$ by at most

\[
8(e^{2\alpha}-1)+(e^{8\alpha(L-1)}-1)
\le9(e^{8\alpha(L-1)}-1)\le\frac\gamma2
\]

provided

\[
0<\alpha\le\frac1{8(L-1)}
                     \log\left(1+\frac{\gamma}{18}\right).
\]

The conjugated inverse is bounded by $2/\gamma$. Sum all twelve
spin/color entries at each site and the four periodic coordinate
tails to obtain exactly

\[
\|S\|_{1,0}\le\|S\|_{1,\alpha}
\le\frac{24}{\gamma}
\left[\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right]^4.
\tag{17d}
\]

At $L=3$ this reproduces W5 (36)--(39) with $a=1$. The bare
mass domain and $\gamma=2/[L^3(L^2-1)]$ are those of PR133's
odd-ratio proof. For the Pfaffian term itself one can also use

\[
\frac12|\operatorname{Tr}(M^{-1}\partial_tM)|
\le\frac1{2\gamma}\sum_{i,j}|(C_f\partial_tM)_{ij}|
\le\frac{96+192L^4}{2\gamma}\|A_e\|.
\tag{17e}
\]

Consequently (17c) is a volume-independent per-link source price
for this complete Gaussian source family, at any prescribed finite
radii; its Gaussian exponent need not be small. For other physical
source rows the literal additional terms in (17a) remain.
The interacting theorem still tests the full shifted $W$ in (3).
No nonlinear or physical composite-source coefficient is removed
to pass that test.

Exponentiating the complete even algebra logarithm bounds its
complete ratio norm by the exponential of this combined price.
No positivity order is asserted for a Grassmann polynomial.
At zero sources, the original real class and W5 nonvanishing
give positive scalar bodies. Projection onto the nonconstant
source coefficients has norm at most one. Body normalization
therefore subtracts the scalar coefficient exactly, without
doubling the source log price. Multiplying the body ratio and
the normalized source ratio reconstructs exactly the complete
ratio in (1); it is charged once.

For a conditional probability on links in $\Lambda$, the scalar
body ratio bound gives the same one-oscillation comparison as
PR133 (11): the normalizing integral lies between the fiber infimum
and supremum. An additional oscillation is not required. This
statement concerns the exact normalized fiber law; the warning
estimate below continues to use the fixed Gaussian law.

## 5. Six original warning categories, one unchanged Gaussian event

All October references in this section mean
`yang-mills-group/OpenAI-YM-20261028` at
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`.
Read `CONNECTED_ACTIVITY_JETS_E6/Alert.lean`, `Many.lean`,
`ResponsePrice.lean`, `Batch.lean` and `Weaving.lean`.

The six alternatives in the *actual* `WarningAt` sum type are:

| Address | Literal detector input | Required treatment in the multiplier proof |
|---|---|---|
| Fine plaquette | `Mask.fine` | Keep the actual fine-mask subtraction and its witness. |
| Coarse bond | `Mask.noise` | Keep the actual prediction and its noise-mask witness. |
| Coarse bond | `Tags.pinMass` | Keep its actual tag factor, including zero-likelihood choices. |
| Coarse site | `Tags.siteMass` | Keep the actual site-frame tag multiplicity. |
| Fine site | `Contract.charges` | Keep forced-coverage and eligibility tests. |
| Fine bond | `cone - 1` in `aura` | Keep `Hot`, the $304B$ exclusion and the active-link cone. |

The first five are multiplied by the literal `enforce` factor and
set to zero when `mandatory` holds; the sixth uses `aura`.
The source proves $|\mathrm{detect}|\le\mathrm{topStorm}$ for
every category. More importantly, `Cash.lease` proves that any
nonzero molecule forces *all distinct addresses* in `blaze p`
into one catastrophe event. Arbitrarily overlapping witnesses are
allowed by `Poll.shattered` and `alarm_bills`; no product of
marginal warning probabilities appears.

Keep the exact integration measure

\[
(F.\mathrm{order}\ G)\mathbin{\mathrm{prod}}X.\mathrm{dice},
\qquad
X.\mathrm{dice}=\mathrm{Poll.sweep}(X.\mathrm{relating}).
\tag{18}
\]

The first factor is probability Haar on the original slice, and
the second is the original common Gaussian law. Suppose the actual factorization has supplied a ratio of the
two physical blocks (1), along paths satisfying Sections 1--4,
pointwise in the same $Y,z,k,V$. The two fixed factors
$L^{-6V_c}/\operatorname{Pf}(C_f)$ and
$e^{-L\chi^TC_c\chi/2}$ cancel algebraically in this ratio;
they remain in the original unnormalized density.

For the warning set $v=\operatorname{blaze}p$, assume the fully
expanded inequality (23) below holds uniformly for those paths.
Submultiplicativity of the complete coefficient norm then gives

\[
\begin{aligned}
&\int\left|
 X.\mathrm{body}(Y,z)\,
 \frac{
 \operatorname{Pf}(C_fM(U'))\,
 e^{-\frac12(\sqrt LQ(U')^TC_c\chi-F(U')^T\eta)^T
                 S(U')(\sqrt LQ(U')^TC_c\chi-F(U')^T\eta)}
 \left\langle
 e^{-W(U',\lambda+S(U')(\sqrt LQ(U')^TC_c\chi-F(U')^T\eta);\eta,J)}
 \right\rangle_{M(U')}
 }{
 \operatorname{Pf}(C_fM(U))\,
 e^{-\frac12(\sqrt LQ(U)^TC_c\chi-F(U)^T\eta)^T
                 S(U)(\sqrt LQ(U)^TC_c\chi-F(U)^T\eta)}
 \left\langle
 e^{-W(U,\lambda+S(U)(\sqrt LQ(U)^TC_c\chi-F(U)^T\eta);\eta,J)}
 \right\rangle_{M(U)}
 }
 \right|_{h,\rho}\,d[(F.\mathrm{order}\ G)\mathrm{prod}X.\mathrm{dice}]
\\
&\le
 e^{\xi\sqrt{\mathrm{fineMonitor}(x)}\,|v|/8}\,
 X.\mathrm{dice.real}(X.\mathrm{catastrophe}(v))
 \prod_{i\in p}H.\mathrm{fair}(i).
\end{aligned}
\tag{19}
\]

Here $U,U'$ are the actual configuration maps of the supplied
ratio at $Y,z,k,V$, and $F$ in their source expressions is the
original source row, while $F.\mathrm{order}$ is the original
October forest's Haar law. These two inherited uses already occur
in the input sources; their roles are distinguished by the full
expressions. The $\xi>0$ in (19), (22)--(24) is the original
scalar warning threshold, never a source vector.

Multiplying by the displayed ratio preserves every detector zero.
Thus the original single catastrophe indicator in
Weaving.statements remains valid. The expectation denominators
in (19) are actual inverse elements in the complete even algebra,
justified by (3); no source coefficient is omitted.

There is no Haar factor to discard: its probability normalization
is used exactly in the `Weaving.statements` proof. The original
tag, chart and Haar Jacobian amplitudes remain in `H.fair`.
No division by a normalized free probability density is introduced.

For a warning set $v$, `Alert.sigh` and the literal fine-bond
census give the same support invoice as PR133:

\[
|\Lambda(v)|\le4L^4(2lB+3)^4|v|.
\tag{20}
\]

Charge the union of changed fine links. Even if different warning
footprints coincide, (20) remains valid; no disjointness assumption
is made. For a general packet, `Splay.crewsC` instead gives

\[
|\mathrm{edgesM}(S,H.\mathrm{unionP}(p),B)|
 \le4L^4(2B+1)^4H.\mathrm{shapeW}(p).
\tag{21}
\]

The shape price in (21) must be charged in the packet's own
account. It cannot be reassigned to $|v|$ when the molecule has
no warnings.

The original warning amplitude is

\[
E(x)=2\,\mathrm{ballCost}(2B)\,u\,
 \exp\left[-\frac\xi4\sqrt{\mathrm{fineMonitor}(x)}\right],
\tag{22}
\]

where $u$ is exactly Census.tubularPrice.
The sufficient localized input test used in (19) is the following
inequality, for every actual $Y,z,k,V$ path in that molecule.
All quantities inside the integral are evaluated at its $U(t)$:

\[
\begin{aligned}
&\int_0^1\Bigg\{
 \frac12\left|\operatorname{Tr}\!\left(M^{-1}\partial_tM\right)\right|
\\
&\quad+\sum_K\Bigg|
 \Bigg(
 -\frac12
  \left(\sqrt L\,(\partial_tQ)^TC_c\chi-(\partial_tF)^T\eta\right)^T
  S\left(\sqrt LQ^TC_c\chi-F^T\eta\right)
\\
&\hspace{32mm}
 +\frac12\left(\sqrt LQ^TC_c\chi-F^T\eta\right)^T
       SC_f(\partial_tM)S\left(\sqrt LQ^TC_c\chi-F^T\eta\right)
\\
&\hspace{32mm}
 -\frac12\left(\sqrt LQ^TC_c\chi-F^T\eta\right)^TS
       \left(\sqrt L\,(\partial_tQ)^TC_c\chi-(\partial_tF)^T\eta\right)
 \Bigg)_K\Bigg|\,
 |\eta_K|_{\rm src}
\\
&\quad+\frac1{1-q}
 \sum_{I,K}h^{|I|}
 \Bigg|
 \Bigg(
 (\partial_tW)\!\left(U,\lambda+
       S(\sqrt LQ^TC_c\chi-F^T\eta);\eta,J\right)
\\
&\hspace{18mm}
 +\sum_i
 \left[
 -SC_f(\partial_tM)S(\sqrt LQ^TC_c\chi-F^T\eta)
 +S\left(\sqrt L\,(\partial_tQ)^TC_c\chi-(\partial_tF)^T\eta\right)
 \right]_i
\\
&\hspace{32mm}\cdot
 (\partial_{\lambda_i}^{\,L}W)\!
 \left(U,\lambda+S(\sqrt LQ^TC_c\chi-F^T\eta);\eta,J\right)
 \Bigg)_{I,K}\Bigg|
 |\eta_K|_{\rm src}e^{\alpha\tau(X(I,K))}
\\
&\quad+\frac q{1-q}\sum_I h^2
 \left|\left(\frac12\lambda^TC_f(\partial_tM)\lambda\right)_I\right|
 e^{\alpha\tau(X(I))}
 \Bigg\}\,dt
 \le\frac{\xi}{8}\sqrt{\mathrm{fineMonitor}(x)}\,|v|.
\end{aligned}
\tag{23}
\]

The complete sum over all $I,K$ in (23) includes every degree;
its weights are exactly W5 (5). The nonnegative coefficient sums
allow this unchanged ordering of the total sum.
The covariance mark has internal degree exactly two and no external
degree, so its displayed last sum is the full sum, not a truncation.
The source-only contact sum contains every original degree-two
contact. The remaining interaction sum includes all degrees.

If (23) holds, then for **each of the six categories and every mixed finite set**
of distinct addresses the integrated invoice is

\[
\left[2\,\mathrm{ballCost}(2B)\,u\,
 \exp\left(-\frac\xi8\sqrt{\mathrm{fineMonitor}(x)}\right)\right]^{|v|}
 \prod_{i\in p}H.\mathrm{fair}(i).
\tag{24}
\]

The positive reserve is the other $\xi\sqrt{\mathrm{fineMonitor}}/8$
per address. This is a deduction from actual operator/source mark
prices and the existing joint-event theorem, not a declaration that
all effective inputs satisfy (23). For fixed already-chosen $L,l$
and level constants, a complete log cost bounded by a fixed
polynomial in `bill(x)` times $|v|$ is paid eventually by the
source's `Delay.monitor_pays`; geometry and all effective-input
constants are chosen before this late-entry limit. A cutoff- or
volume-dependent gap loss cannot be hidden in those constants.

For seed packets, retain the actual exponent from
Revenue.steam_prices. In its independent seed admission test,
the sum of
\[
C\,\mathrm{bill}(x)^5|A|
\]
and the **entire left-hand integral in (23)**, evaluated for the
actual packet replacement confined to (21), must be at most
\[
\frac12\beta\mu t_f^2|A|.
\]
Subtracting the original $\beta\mu t_f^2|A|$ gives precisely
$-\beta\mu t_f^2|A|/2$, so the complete packet amplitude is at most
$\exp[-\beta\mu t_f^2|A|/2]$. This instruction specifies exactly
the same fully expanded integral (including the Gaussian source
terms), with no changed norm. Equation (21) is only its link census;
it is not itself a log price. The six-warning bill is not used to
pay a warning-free packet.

## 6. Hard flags, complete forced copies and strictly unused reserve

All eligibility and hard-state tests stay in the actual amplitudes;
they are not differentiated. The coefficient norm can be multiplied
by their scalar indicators. Gauge derivatives are claimed only for
the smooth factors for which the original ordered-jet germ and
direction estimates are separately provided. The value estimate
(13) is not a new theorem about derivatives of a hard flag.

The local ratio bounds do not yet create a forced gas. If the actual
factorization and original support bookkeeping supply the complete
unforced `Ready` and forced `Hit` families, the original W5 (35)--(37)
apply with every positive multiplicity retained:

\[
\operatorname{manyW}(w,(n_i))=\prod_i\frac{w_i^{n_i}}{n_i!},
\qquad n_i\ge1.
\]

One explicit strictly reserved choice, in the *existing* notation,
is

\[
\begin{gathered}
t=2,\qquad \sigma=\frac12,\qquad q\le\frac12,
\\
0<\eta=\min\left(\frac14,
                       \frac{\delta'}{16(2B+1)^4}\right),
\\
\gamma\le\min\left(\frac\eta{32},
                         \frac\delta{8(2B+1)^4}\right),
\qquad e^\mu c\le\frac\eta{16}.
\end{gathered}
\tag{25}
\]

Indeed, expanding both restoration contributions gives

\[
\begin{aligned}
\frac{t e^\mu c}{1-\sigma}
 +\frac{t\gamma}{(1-\sigma)(1-q)}
&\le4e^\mu c+8\gamma
\\
&\le4\frac\eta{16}+8\frac\eta{32}
 =\frac\eta2<\eta,
\\
\frac{4(2B+1)^4\eta}{\delta'}&\le\frac14<1.
\end{aligned}
\tag{26}
\]

Thus half the first restoration allowance is unused, and the
second-tree ratio is at most $1/4$. Its full forced-copy tail is

\[
\sum_{\substack{\text{connected copies hitting }x\\
              \text{at least one forced atom}\\\operatorname{card}\ge m}}
 e^{A\operatorname{coverNumber}(B,\mathrm{full\ support})}
       |\operatorname{manyW}|
\le\frac43\,2^{-m}e^{-\mu}\eta.
\tag{27}
\]

Repeated integrated molecules keep their occurrence factorials.
The original single-molecule warning event is charged at its
distinct addresses before those copies are formed; repeating a
label does not create independent copies of its physical event.

## 7. Acceptance boundary and first missing physical estimate

The proved new results are the moving-Gaussian identity (6), the
fixed-mark total response (11)--(13), the full-source physical
application (1)--(8a), the bare full-read mark estimate (15), and
their conditional same-event invoices (19)--(24). Equation (13)
charges the interacting response absent from PR133's bare ratio.

The remaining checks are concrete:

1. The actual chart decomposition must express the entire fermion
   factor, with its exterior factors and original scalar retained,
   through the localized ratios being invoiced. A bounded localized
   update can still depend on the exterior gauge field.
2. The effective $M$, weighted $S$, complete shifted (2) and its marks
   must satisfy (3), (13), (17) and (23) uniformly on *every* path
   used by the forced comparison. #137's near-flat tube cannot
   establish this on arbitrary rough configurations. Possible
   near-zero/saturation sectors need their own actual supplier.
3. Actual gauge-read supports and complete source/jet norms must
   pass the original `Rep/Intake` and symmetry conditions before
   `Target.issue` can be instantiated. Value bounds do not create
   local activities or smooth hard flags.
4. The complete post-multiplier hit prices must fit (25), or another
   allowed original choice, with distinct reserves for direction
   anchors, origin-to-hit conversion and the two cluster trees.

The accompanying exact finite verifier checks the full declared
twelve internal generators and twelve external source tags,
including the covariance-normalization response and negative
controls for its omission. It is an auxiliary algebra check,
not a finite simulation or a proof that the physical effective
trajectory satisfies the stated input inequalities. No Lean theorem
or build is claimed for this packet. Scientific scores and all
frozen criteria remain unchanged.
