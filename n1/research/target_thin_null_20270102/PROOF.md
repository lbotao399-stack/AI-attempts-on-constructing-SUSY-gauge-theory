# From the first field equation to a single approximation on a finite list

We use the [field equations of the schedule](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md), §3 through the first implication in (15), and the [generation argument](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md), §8, (24)–(27). The estimates for the actual lattice theory enter as hypotheses. This note identifies the estimates and proves the passage to the approximation theorem. We give the Lean names under `TargetThinNull`.

## 1. Two residuals with one divisor

Fix the array $X$, the cutoff function $c$, couplings $\beta$, cutoff indices $\phi$ and period indices $\psi$. At $(i,j)$ write $m=\psi(i)$, $n=\phi(j)$, $I$ for the lattice integral, $Z$ for its vacuum and $\omega$ for its normalized value. The symbol $Z$ here denotes the scalar vacuum at these indices, distinct from the matrix parameter of `RawArray`. The physical word $q$ can be empty. A row $D$ is a finite list of coefficients and words, with order and repetitions retained. Write $Dq$ for appending the same spectator on the right of every word.

[Density](TargetThinNull/Density.lean), [Pack](TargetThinNull/Pack.lean) and [Right](TargetThinNull/Right.lean) identify the row numerator with the integral of its single Grassmann observable. The tame bounds allow integration of finite linear combinations. To compute the numerator of $Dq$ multiply by the ordered insertion for $q$ inside this integral. This is important when the two factors depend on the same gauge field. The [response identities](TargetThinNull/Responses.lean) follow, for example, from the pointwise decomposition
$$
     D = R-G-s\,1
$$
of the packed observable, with tame $R,G$. They may also be supplied directly under the integral. Here $G$ is the renormalized remainder in (13) and $s$ is the scalar subtraction in that equation. In the following estimates $x=N_{mn}/p_m$ and $d>0$ denotes a decay constant.

Assume $I(R)=0$ and
$$
 \begin{aligned}
 |I(Rq)|&\le Cx^K e^{-dx}|Z|,\\
 |I(Gq)|,\ |I(G)|&\le Cx^{-1/20}|Z|.
 \end{aligned}
$$
These are the two uses of (14a), the exact equation with the empty word and the separated estimate for the equation with $q$. In the notation of [Estimates](TargetThinNull/Estimates.lean), $K$ may be real. Taking $t=-s$ yields
$$
 |I(Dq)-tI(q)|,\ |I(D)-tZ|
       \ \le\ C(x^K e^{-dx}+x^{-1/20})|Z|.
$$
Thus the sign in (14b) and its empty-word estimate are consequences. No bound on $|s|$ occurs. For any witness $t$ and tolerance $\epsilon$ in place of the displayed cost, nonvanishing of the original vacuum and subtraction give
$$
 |\omega(Dq)-\omega(D)\omega(q)|\le \epsilon(1+|\omega(q)|).
$$
Conversely the choice $t=\omega(D)$ makes the second residual zero, with the first exactly $|Z|$ times the absolute connected value. See [Residual](TargetThinNull/Residual.lean) and [Optimal](TargetThinNull/Optimal.lean).

## 2. Which limits the test detects

Fix a finite family $D_j$ of rows and coefficients $b$. Write $D(a)=\sum a_jD_j$. Require that $q$ be disjoined and each listed word of $D(b)$ be disjoined after appending $q$. A zero coefficient leaves the word in the list, so these tests apply to every $D_j$. On the [ordered filter](TargetThinNull/Order.lean), eventual means that for every sufficiently large period index the property holds for all sufficiently large cutoff indices, with onset allowed to depend on the period. Convergence follows by taking the cutoff limit first, then the period limit. Separation on the torus eventually follows for each fixed list.

The [trial](TargetThinNull/Test.lean) requires for every $\epsilon>0$, at arbitrarily late periods and then arbitrarily late cutoffs at that period, coefficients $a$ within $\epsilon$ of $b$ and a single scalar $t$ satisfying both residual bounds with tolerance $\epsilon$. This is equivalent to the continuum identity
$$
     W(D(b)q)=W(D(b))W(q).
$$
Indeed the vector of the connected values of the $D_j$ and the reading of $q$ converges along the ordered filter. The function
$$
     (z,u,a)\ \longmapsto\ \frac{|\sum_j a_j z_j|}{1+|u|}
$$
is continuous. A strictly positive limiting value at $b$ would give a positive lower bound eventually in the indices and throughout a fixed neighborhood of $b$, contradicting the trial. In the reverse direction use the fixed vector $b$ and the canonical witness just described. This proves [`equivalent`](TargetThinNull/Equivalent.lean), with no compactness assumption on the scalars. In [`cluster`](TargetThinNull/Selection.lean) the constants $C,K,d$ can be chosen after fixing the coefficient tolerance and period, before the cofinal cutoff test. The cost tends to zero for that choice, since $x\to\infty$. This implies the trial.

## 3. Position and the common polynomial

Push a row through the label quotient $\pi$ and lift the spectator through any right inverse. The test functions stay fixed. Equality of readings for disjoined words transfers the identity of §2. [`at_front`](TargetThinNull/First.lean) rewrites the reflected test of $D$ with a future spectator $w$ and testing word $u$ as the ordinary reading of $D$ followed by $w$ and then the reflected word `rf o u`. It uses the existing periodic and limit laws, including the prescribed grading. There is no exchange of the equation with $w$ by hand. The new list satisfies the separation requirements under the legality hypotheses.

It follows from [`number`](TargetThinNull/Number.lean) that this row agrees in all the reflected tests with the single constant $W(D)$. More generally [`equation`](TargetThinNull/Equation.lean) allows an initial equality, on the full list, to a lower polynomial plus an image row. The polynomial and the image row are fixed first. The trials for that image row may depend on the appended word. Adding the same constant to the lower polynomial now discards the original row on the whole list, provided the empty word is allowed. This order of choices prevents a separate fit at each spectator.

## 4. Full equations and their top components

Let $H$ be a subspace of a finite-dimensional complex normed space $E$ and $Y_q$ the equations at interior level $q$. Assume

* every converging sequence of unit vectors of $Y_q$, along any strictly increasing subsequence, has limit in $H$,
* eventually $\dim Y_q\ge\dim H$.

Fix any complementary subspace and let $R$ denote projection onto $H$ along it. Given $0<\eta\le 1/2$, eventually
$$
    \|(1-R)y\|\le\eta\|y\| \qquad(y\in Y_q).
$$
Otherwise there is a violating unit-vector sequence. Compactness gives a convergent subsequence, whose limit is in $H$ and still violates the bound with weak inequality on the wrong side. This contradicts $\eta>0$. The projection is now injective on $Y_q$, and the rank bound makes it bijective onto $H$. Write $J_q$ for the inverse followed by inclusion in $E$. Then
$$
   \|J_q x\|\le 2\|x\|,\qquad
   \|J_q x-x\|\le 2\eta\|x\|.
$$
[`coherent`](TargetThinNull/Coherent.lean) chooses the maps once. For a fixed tail on which the inverses exist, uniqueness makes every later tolerance estimate apply to the same maps. On the omitted finite part one can take zero.

For any linear top-component map $P_0:E\to B$, with $B$ finite dimensional, $P_0J_q$ converges to $P_0$ restricted to $H$ in operator norm. [Basis](TargetThinNull/Basis.lean) takes preimages in $H$ of a basis of $P_0H$. Their number is $\dim P_0H$, possibly zero. This avoids imposing a rank hypothesis after projection. Suppose the free directions $a_i$ span $B$ together with $P_0H$ and their replacements $u_i$ satisfy $u_i-a_i\in P_0H$. Then the replacements and the chosen projected basis still span $B$. These hypotheses correspond to steps 1–3 of §8. The direction condition and lower rank above require the full ultraviolet input of the field equations.

## 5. A fixed column table at each cell

Fix the label, its test function $f$, the allowed open set and a finite list of future words. At level $q$ write $M$ for its cumulative scale, $w=k/2$ for the dimension, $Q$ for the slow factor and $A$ for the fixed cost constant. In [Columns](TargetThinNull/Columns.lean) the prices are
$$
    \kappa=Q M^{-(w+1)+8/100},\qquad
    R=Q A M^{w-4+1/100}.
$$
There are at most $AM^4$ cells. Require $g_j=\chi_j f$ with $\sum_j\chi_j=1$ where $f\ne0$. The $g_j$ must be test functions. They need no common bound from the identity itself. Each cell has a finite legal table of words and linear coefficient maps on $B$. Call the resulting list $F_j(y)$. Only its scalar evaluations need be linear. For tolerance $\delta$ the following are the three requirements.

1. Each $F_j(u_i+y)$ has the [volume test](../target_thin_volume_20270102/TargetThinVolume/Cell.lean) at cost $\kappa$ for some $\|y\|\le\delta$.
2. Each $F_j(P_0x)$ for $x\in Y_q$ has the field equation of §3.
3. The difference of the target piece and $F_j(y)$ has the volume test at cost $\kappa R$ for some $\|y\|\le Q R$.

The tests in 1 and 3 include the choice of one lower polynomial on the given list and the bounds on the remainder. These are physical inputs. For 2 apply §3 to $J_q x$ on the finite lifted basis of §4. Its changes of top component are uniformly small in the cells. Equations can depend on the cell. The lifted basis is common to all cells at this level. [Board](TargetThinNull/Board.lean) combines these tests. The identity for the sum of the pieces holds in all the reflected scalar readings by linearity in the test. Indeed every partial sum has support in the support of $f$. This keeps the insertions separated while applying the linearity law, including when some of the $\chi_j$ vanish. See [Weights](TargetThinNull/Weights.lean) and [Assemble](TargetThinNull/Assemble.lean).

## 6. The choices of levels

For every $\delta>0$ assume there are arbitrarily large levels with all the tests of §5 simultaneously. The directions, scale sequences and cost constants are fixed before $\delta$. For each $i$ first make the projected basis error at most $1/(i+1)$ on a tail. Choose a passing level $\tau(i)\ge i$ there for the same tolerance. Thus $\tau(i)\to\infty$. [Diagonal](TargetThinNull/Diagonal.lean) needs neither consecutive levels nor a common choice for all test functions.

Take $x_q\to\infty$, $M_q\ge\exp(c x_q)$ eventually for some $c>0$, and $Q_q=\exp(C(1+\log\log x_q)^3)$ for fixed $C\ge0$. The schedule bounds persist under $\tau$. The product of the cell count, gain and price has power
$$
    4+(w-4+1/100)-(w+1)+8/100=-91/100.
$$
The finite-dimensional spanning argument and absorption of the slow factors are supplied by the [quotient estimate](../target_thin_quotient_20270102/TargetThinQuotient/Quantitative.lean). It gives one lower polynomial for all words on the list at cost $C' M_{\tau(i)}^{-9/10}$ in the reflection seminorm. For $M_{\tau(i)}\ge1$ this gives the requested $-4/5$ exponent. The [last theorem](TargetThinNull/Root.lean) uses the existing polynomial equivalence and generation theorem on precisely the original $\phi,\psi$. Neither subsequence is reselected to suit the column table. The field estimates, the quotient identifications and the low-dimensional input remain visible in that theorem.
