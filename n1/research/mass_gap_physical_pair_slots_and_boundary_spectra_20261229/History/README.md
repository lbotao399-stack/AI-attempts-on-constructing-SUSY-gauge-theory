# Measured tags and the auxiliary occupied reading at finite cutoff

The finite identity has two stages. At fixed original links, form the ordinary measured tags by the ternary kernels. At fixed auxiliary history, center only the remaining microscopic variables and apply the auxiliary columns. The empty terminal coefficient equals the original measured coefficient on **each** history. Integration returns the original scalar for any common normalized chain under the hypotheses below. A prescribed nonempty test or a prescribed held density requires more information about that history.

The packet’s new Lean results belong to `XuGap.Sprint27`. The kernel derivation, the mixed coefficient calculation for the actual rows, the continuity argument and the tests below are mathematical arguments accompanying those results. The source references in [SOURCES.tsv](SOURCES.tsv) use the public revision `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.

## 1. Form the tags on the original links

Fix positive spacing $a$ and an even fine side divisible by every required power of three, with admissible retained sides. Write $Q_r$ for the composite tree down to width $h_r=3^r$, with $Q_0=I$. At each step the $81$ sites of a cell are transported to its corner by increasing coordinate paths, with weight $1/9$, spin unchanged and real adjoint color transport. Each next link is the ordered triple of the preceding links. The internal paths stay within their cells. The physical A convention has antiperiodic spin on all four axes. The tree uses the original links throughout.

For two ordinary tags with data $f_r,f_s$, put
$$
 v_i=(ah_i)^2Q_i^T f_i,\qquad A_i=\sqrt a\,v_i^T
 \quad (i=r,s).
$$
The subscripts label the two occurrences even when their levels coincide. Stack the rows in displayed order in $A$. Write $\Delta=C^{-1}$ for the **charge inverse** on the fine slots, and $\Delta_b$ for its counterpart at level $b$. The pairing here is bilinear. These two ordinary tags are distinct from the equation–ordinary block of *Joint kernel* (2), which uses the equation row and has no shared noise from that row.

Here is a direct check of the shared births. Write $Q_{i:b}$ for the composite from level $b$ to level $i$, so $Q_i=Q_{i:b}Q_b$. From disjoint cells and orthogonal adjoint transport, $Q_b \Delta Q_b^T=\Delta_b$. Translate each new field by its conditional mean. The normalized plus Gaussian in the increment $\zeta_b$ has precision $3C_b$ and field contraction $-\Delta_b/3$. The change to two **left sources** reverses that sign. Translation is triangular with unit Berezin Jacobian, so the increments at distinct births contribute no cross pair. The retained field is
$$
 \chi_i=3^{-i/2}Q_i\lambda+
 \sum_{b=1}^i 3^{-(i-b)/2}Q_{i:b}\zeta_b .
$$
Thus the signal in $(ah_i)^{5/2} f_i^T\chi_i$ is $A_i\lambda$. For $1\le b\le\min(r,s)$ the left pair from that increment is
$$
 \frac{(ah_r)^{5/2}(ah_s)^{5/2}}{3}
  3^{-(r+s-2b)/2} f_r^T Q_{r:b}\Delta_b Q_{s:b}^T f_s
 = a3^{b-1}v_r^T \Delta v_s .
$$
Later increments cannot supply both letters. Consequently the pure tag noise is $N(\tau)=1+\nu\tau_1\tau_2$ with
$$
 \nu=\frac{a(3^{\min(r,s)}-1)}2\,v_r^T \Delta v_s .
$$
A width-one mark shares no increment. At levels $1,2$ there is exactly one contribution, $a v_1^T\Delta v_2$. This is the zero-based list in `birthList` and the sum in `shared_births`. The Lean proof starts from that list. The argument above uses the normalized kernel of *Exact blocking* §2, *Chain* (1)–(5) and *Joint kernel* (1)–(2). It needs no inverse of the fermion operator.

Let $Z_U(\rho)$ be the undivided width-one U01 polynomial in left source order at fixed links $U$, with the gauge weight still outside. With tags ordered before residual letters, the joint polynomial is
$$
 P_U(\tau,\rho)=N(\tau)Z_U(A^T\tau+\rho).
$$
Indeed the permutation sum in `orderedWord` is multilinear and alternating in its rows. Swapping two rows pairs permutations by transposition on those two positions, which changes the sign and leaves the paired positions unchanged. The invalid degrees vanish. Expanding the substitution therefore gives the left coefficient of the concatenated selected rows and coordinate rows, with the sign for their **total** length. This is exactly the table read by `actual_mixed` before multiplying by $N$ in `noisy`. This calculation connects the concrete table to the substitution in `joint`, for which `mixed_survives` is stated.

## 2. Strip the remaining contact once

Let $B$ map fine coefficient columns to terminal ones, so the source substitution is $B^T\eta$. For the tag word $J$ taken by ordered left contractions, `move_tags` gives the coefficient of
$$
 R_U(\tau,\eta)=e^{-\eta^T B \Delta B^T\eta/2} P_U(\tau,B^T\eta).
$$
Each residual quadratic factor has even degree. Both crossings with a tag derivative contribute a minus sign, and the two signs cancel. The inverse is supported only on the residual slots. In particular, with $Z_U^c(\rho)=e^{-\rho^T\Delta\rho/2}Z_U(\rho)$, expansion gives
$$
 R_U=N(\tau)\exp\!\left(
   \tfrac12\tau^T A \Delta A^T\tau + \tau^T A \Delta B^T\eta
 \right) Z_U^c(A^T\tau+B^T\eta).
$$
The two mixed halves **add** by skew symmetry of $\Delta$ and anticommutation of the letters. For a tag $i$ and terminal coordinate $d$, let $B_d$ denote row $d$. The first mixed coefficient is
$$
 [\tau_i\eta_d]R_U =
 Z^c_{U,2}(A_i,B_d) + (A_i \Delta B_d^T) Z_U(0)
 = Z^{\rm left}_{U,2}(A_i,B_d).
$$
A pure noise pair and a pure residual pair each miss this bidegree. The mixed fine contact remains. Centering the full joint source would incorrectly remove it. This formula is pathwise and applies also to singular $B$ and zero vacuum.

As a sign check using `unit_mass_matrix` and `unit_mass_vacuum`, take unit mass, $a=1$, side $12$, identity links, one measured step and one auxiliary step of width $3$ with zero wave. Use the root at zero for both, equal color, measured spin $0$ and terminal spin $1$, each a unit test. The unit-mass matrix is $C$, its vacuum is $1$ on this even side, and square completion gives $Z_U^c=1$. The plus block of $\Delta$ has $\Delta_{01}=+1$. The signal is one on the measured cell in that spin and color. In each axis the four draws from $\{-1,0,1\}$ have counts $19,16,10$ at offsets $0,1,2$. No other lift meets this cell on side $12$. The mixed coefficient is therefore
$$
 \frac{9}{\sqrt3}\left(\frac{45}{81}\right)^4 =\frac{625}{729\sqrt{3}}>0 .
$$
This fixed-link diagnostic uses the variable mass parameter of U01. It makes no assertion about a tuned massless expectation.

For the empty terminal word `empty_return` gives $[\tau_J]R_U(\tau,0)=[\tau_J]P_U(\tau,0)$. The two-tag reading of `two_return` is
$$
 Z^{\rm left}_{U,2}(A_r,A_s)+\nu Z_U(0).
$$
Its fine contact, if the first term is expanded using $Z_U^c$, contributes a further $a v_r^T \Delta v_s\,Z_U(0)$ exactly once, as in *Chain* (5). Converting this entire two-tag reading to field order multiplies it by $-1$. In general use $p(k)=(-1)^{k(k-1)/2}$ for the complete $k$-letter left coefficient. For $k$ marks placed to the right of $n$ future fields, conversion back to an ordinary future source gives $p(n)p(n+k)(-1)^{nk}=p(k)$ on the tag-first coefficient. The carried-ket convention of *Chain* §2 includes $\mathrm i^k$ and needs its own $\mathrm i^{k\bmod 2}$ conversion. One must keep odd intermediate words.

## 3. Supply the same auxiliary history

The index $j$ of *Bands* (1) counts convolutions. The measured box uses $j=1$, multiplier $2/(M+1)$ and squared box in the free graph. The auxiliary column uses $j=4$, multiplier $1/M$ and eighth power there. The individual measured paths and their root phases are retained. Neither multiplier replaces the ordinary physical row normalization above.

In the auxiliary step of width $L$, form the full signed displacement for each of the $L^{16}$ draws from four independent centered four-dimensional boxes. Average the transported entries over the draws and 24 axis orders. Keep every lift, including distinct lifts with a common endpoint. Multiply by $L^2/\sqrt L$ and the one-particle wave $e^{z/2}$. In A, a backward hop uses the spin seam of the corresponding forward edge. In magnetic P, spin is periodic and the gauge seam is included once. With steps $S_1,\ldots,S_q$ numbered from fine to coarse, the product is $B=(e^{z_q/2}S_q)\cdots(e^{z_1/2}S_1)$. This reverses the level numbering used in *Readings* (1). `composite_reset` identifies the result with successive exterior substitutions after a single microscopic reset.

For a physical interpretation, fix the prescribed predictor, root choices, repairs, compatible links, scales and fitted waves. Use those same data for every test of a given history. In particular, `History.data` itself only supplies a block for each bond at each path and label. The equalities of its inputs with the physical choices, the fixed block schedule, and their measurability require verification. The compatible auxiliary field does not replace the fine links in the measured tests or gauge weight.

Write $x_0$ for the fine links and $x_q=Y$ for the terminal links in integration order. Let $\mu_i$ be normalized link Haar and $w_i(x_{i-1},x_i)$ the nonnegative measurable `Bond.read` with integral one in $x_i$. For the intended joint law one must verify the representation
$$
 d\mu_0(x_0)\prod_{i=1}^q
 \big[w_i(x_{i-1},x_i)\,d\mu_i(x_i)\big]\,
 \kappa_{x_0,\ldots,x_q}(du),
$$
with the original gauge weight outside this expression and a measurable probability kernel for the complete label record $u$. For example, if the original step has a measurable finite label kernel $k_i(x,y,du_i)$ relative to coarse Haar, depending only on the two link arguments, take $w_i=k_i(x,y,\mathcal U_i)$ and use $k_i/w_i$ on positive fibers, with any fixed probability on zero fibers. The product of these conditional laws then gives the displayed factorization when the step measures multiply. If gauges depend further on past labels, the gauge marginal must still be proved to have the displayed chain form. A normalized joint law alone does not imply that factorization. At a prescribed $Y$, fix the actual last-bond density relative to Haar and the conditional label law there. An almost-everywhere choice leaves the identity point undetermined.

## 4. Integration and the held reading

For the empty terminal word put $F(U)=g(U)[\tau_J]P_U(\tau,0)$, including the original gauge weight $g$. The empty-word integrand is constant in the labels at each path. Only probability at that path is needed for this step. `held_empty` is an equality of nested integral expressions with `complexOut` for every terminal argument. For measurable $F\in L^1(\mu_0)$, Tonelli gives
$$
 \int |F(x_0)|\prod_{i=1}^q w_i\,d\mu_0\cdots d\mu_q
 =\int |F|\,d\mu_0 <\infty
$$
by integration from $q$ back to $1$. Fubini now applies to both components. The terminal function $Y\mapsto\operatorname{complexOut}_z F(Y)$ is integrable and its integral is $\int F\,d\mu_0$ by `complexOut_integral`. For the chain of length zero the result is the original function.

For `tree_then_four` the hypotheses on `twoDensity` can be checked at finite cutoff. Each triple link and each tree entry is continuous by finite products and the adjoint formula. Induction in `Boxes` gives continuous signal rows, hence continuous $\nu$. On the nonzero gauge-weight set, `actual_slack_admitted` gives the bound $1023/1024$ required by `actual_weighted_word_continuous`. Apply the latter at degrees two and zero, using `fieldWord_empty` at zero. The density is the negative of the weighted degree-two field word plus $\nu$ times the weighted vacuum. It is therefore continuous on compact link space, measurable and integrable. The same argument covers `integrate_numerator` with continuous rows. These hypotheses are explicit in the Lean signatures.

For a nonempty test, `occupied_readings` commutes a finite conjugated sum with the nested integrals. It requires label integrability for **each path and word** and `Valid` at $Y$ for each resulting weighted path function. Recursively, at each bond the finer condition holds for every intermediate link, and the finer integral times that bond is integrable in its input. These suffice for the nested equality. To read it as a single integral against the original held measure, also establish the joint law and absolute integrability of the original coefficient on that fiber. A sufficient criterion at fixed cutoff is joint measurability, a measurable label kernel, bounded label coefficients and gauge weight, and bounded measurable bond densities. Under these conditions each finer integral is bounded by the corresponding product of bounds, so both the recursive tests and absolute Fubini hold. This criterion makes no uniform estimate in cutoff.

A sharper check for the two A tags is available. Suppose the block schedule is fixed and the fitted waves have finite upper bounds at this cutoff. Each matrix entry at step $i$ is bounded by $e^{z_i/2}L_i^{3/2}$ since the transport has entries of modulus at most one and the draws and orders form an average. Every coefficient after substitution is a finite sum of products of such entries, fixed charge entries and fine coefficients. The weighted fine coefficients are bounded by the same continuity argument, now applied to each concatenated list. The absolute value of each weighted coefficient is therefore bounded by a finite constant independent of the path and label. The unweighted label coefficient at each fixed path is bounded in the labels as well. Under joint measurability and the probability-kernel hypothesis, Tonelli then gives global absolute integrability and finite fibers for almost every $Y$. For the recursive **every-link** condition it suffices that the integral of the product of the first $i$ bond densities over all their finer links be finite at every intermediate endpoint for $1\le i<q$ and at the specified $Y$ for $i=q\ge1$. Indeed this prefix integral times the same constant dominates the iterated absolute coefficient there, by induction. This gives a concrete sufficient test even for unbounded bonds.

For example, with Lebesgue probability on $[0,1]$ take $w(x,y)=1$ except $w(x,0)=1/x$ for $x>0$. Each row integrates to one, yet even $F=1$ gives a divergent held integral at $0$. On nontrivial link spaces the same example uses the terminal identity singleton of Haar measure zero and the input function $\sum_{j\ge1}\mathbf{1}_{E_j}/\mu_0(E_j)$ on countably many disjoint open sets of positive Haar mass. This function is finite at every input and has infinite integral. Totalized integrals at exceptional fibers cannot prove a physical pointwise reading. Even bounded normalized bonds $1$ and $2y$ give different held densities for $F=1$, with equal total mass.

Explicitly, if $a_{J,K}(x,u)$ is the ordered terminal coefficient $[\tau_J\eta_K]R_{x_0}$ and $c_K=[\eta_K]\Phi(\xi)$, the finite sum moved inside is $\sum_K\overline{c_K}a_{J,K}(x,u)$. The conjugate test in `occupied_readings` uses $\langle\Omega_+,X_{i_1}\cdots X_{i_k}\xi\rangle$ in increasing order. By the *Occupied words* erratum, $X_i\Omega_+=0$. Thus the plus test selects only the empty word. Identifying the full coefficient vector with a separately constructed interacting output ket in *Readings* (2) needs the original history identity.

## 5. Scope of the magnetic specialization

In `magnetic_four` and `common_return`, the P input is the original occupied prescription. The four creator coordinates give the full double mass by `double_mass`, since each single insertion contributes a minus sign. The marked table uses both original profiles and the square of `Micro.mass`. The vacuum uses its own zero-tag table. The contact put into `pack` cancels under the reset. Taking the real part, using `twistedGauge` and applying $e^{-u}$ once gives exactly `atTerminal` for the two columns on the same chain, and their integrals are the corresponding compensated scalars. The probe $3^{p.j}$ in `Held` is independent of the convolution index. Pointwise division by the fine vacuum is invalid on the nonzero marked sector.

This identifies two scalar readings. It leaves the physical registration of the history, the P sign and Berezin comparison on the required support, the stationary rows and the ordered expansions `Marked.original` and `Unmarked.original` outside these lemmas. No uniform interacting estimate, identification of A with P, or continuum conclusion follows.
