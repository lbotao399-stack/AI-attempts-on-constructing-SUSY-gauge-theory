# Chiral signs, local scalars and the integrated terminal remainder

## 1. Which observable is being bounded?

Use the massless adjoint SU(2) half-overlap with 4AP spin, periodic gauge links, trivial imposed center and zero angle. Retain the smooth collar, orientation, original integrated vacuum and saturated terms. Source names below refer to [the inventory](SOURCES.tsv). All analytic implications retain the hypotheses of their cited inputs, including the underlying integration estimates.

Use **Common** (1)–(3) and **Limits** §1. Index the selected physical periods by $i$ and the common depth subsequence by $j$. Write “eventually” for
$$
  \exists i_0\quad\forall i\ge i_0\quad\exists j_0(i)\quad\forall j\ge j_0(i).
$$
A test list or a finite window may affect both thresholds. If $u_{ij}\to u_i$ for each sufficiently large fixed $i$ and $u_i\to u$, then $u_{ij}$ tends to $u$ in this sense. Indeed any open neighborhood of $u$ eventually contains $u_i$ and then its cutoff tail. We use this consequence of the iterated limits. We never infer the existence of either limit from it.

Choose the weight-three chiral bilinear $\varphi=\mathsf M_+$ of **Sectors** (6) and **Application** (2). Use the actual weight-three label representative of **Anomaly** 188–205, allowing its opposite-chirality mixing. Its reference conversion for an unscaled pair is $a_r^{-3}h_r^2$ and the starting column is **Products** (3). This keeps the inverse readings, the $a_T^4$ density factor, all physical units and the same numerical bare fit. There is no clover in this particular label.

Fix a cell side $\ell=3^h/2$ and common faces as in **Limits** 289–324. For large retained periods $d$, $M=d/\ell$ is an even integer. Put one smooth unit-integral test in a central cell, called the root. For $k=4,5,6$ place the $k-1$ followers in independent spatial translates of their own cells, using offsets
$$
 x=(x_1,\ldots,x_{k-1})\in X_d=
 \big([-M/2,M/2)\cap\mathbb Z\big)^{3(k-1)} .
$$
Choose a distinct fixed time cell for each slot, including the root and a spare spectator. Choose the profiles about the same relative spatial center in their respective cells. All support margins are fixed and positive. These choices fit for all sufficiently large $d$, prevent all coincidences even at repeated spatial offsets and sample the whole spatial torus. Use fixed lifts around the origin before taking limits. For any fixed finite $X\subset\mathbb Z^{3(k-1)}$ all its tuples fit eventually. No coefficient equality between different tuples is required.

Write $A$ for the full source polynomial on a chosen list, normalized by the one integrated vacuum. Independent commuting square-zero variables encode these even insertions (**Local** 24–38). Restricting to a sublist gives the coefficient computed with that sublist alone. The initial multi-label counterterms vanish on disjoint supports by **Products** 596–635. The translation prescription changes no such connected coefficient by **Translations** 242–272. Each singleton has charge two modulo four, so its scalar and expectation vanish. Indeed **Charge** 127–139 preserves the sum of the labels' charges at each step and **Anomaly** (2) gives the exact physical selection rule. All odd-length moments and odd-length scalar coefficients therefore vanish at finite regulators. The square-zero algebra uses the actual coefficient of each marked set, with no additional factorial.

Factor
$$
 A=e^W R,\qquad W=\sum_{s<N}(W_s-W_s^{\rm loc}),\qquad R(0)=1.
 \tag{1}
$$
Here $W$ is the deterministic marked scalar extracted in the **common** integration. $R$ retains the remaining regular exponent, exceptional packing, all mask corrections and the integrated terminal pairing divided by its own empty pairing. One may equivalently define $R=e^{-W}A$. **Products** (4)–(9), **Local** 362–386 and **Reflection** (10)–(12) specify this split. The identity $\chi f=c+\chi(f-c)-(1-\chi)c$ requires the last term in the packing. The common unmarked compensation cancels between numerator and denominator. No local inverse of a vacuum weight is used. The finite nilpotent logarithm of **Translations** 207–220 gives
$$
 [I]\log R=[I]\log A-[I]W .
 \tag{2}
$$
This is the terminal remainder tested below. A bound on the integrated *full* log is tested by simply taking the subtracted scalar in (2) to be zero.

## 2. A uniform spatial sum for the extracted high derivatives

For a fixed label list $I$ of size $k$ above, let $a_{sn}(x)$ be the sum of the absolute scalar costs at step $s$ and cover $n$, over the integration roots, evaluated for the tuple $x$. Use the grouping on recorded supports of **Connected** 45–78. Do not take absolute values inside any grouping required by that estimate. The scalar subtraction at a common point is zero on this list. Put
$$
 M_s=M_{0,s}=a_0/a_s,\quad r_s=M_s^{1/20},\quad
 R_x=\ell\max_b |x_b|_\infty .
$$
Here $a_s$ denotes the mesh spacing. The constants $r_s$ and $L$ in this section denote the twentieth root and a counting constant, respectively. The source radii and the step ratios in the original notation have different meanings. Centered representatives compute the periodic distance. There are constants $A_0,D,L,H$ independent of $d,N,s,n,x$, with $L$ a positive integer, such that
$$
\begin{split}
 a_{sn}(x)&\le A_0 r_s (1+n)^4 e^{-2n},\\
 a_{sn}(x)>0&\implies r_s^{19}\le D(1+n),\qquad
 \rho(x):=\max(0,R_x/H-1)\le n,\\
 \#\{x\in X_d:a_{sn}(x)>0\}&\le L^{15}(1+n)^{15}.
\end{split} \tag{3}
$$

To prove the first line take $\epsilon=1/20$ in **Products** (6). Here $w_I=4-k$, so the per-root exponent-two cost is $C M_s^{-k+1/20}$. For each tuple use the same number of labels and the same profile norm bounds. These are estimates on the unevaluated arrays, independent of the locations. A contributing entry must reach the root profile. By **Columns** 398–410 and **Products** 657–681 the physical reach is at most $C(1+n)b_s a_s\le C'(1+n)M_s^{-19/20}$. Thus at most $C''a_s^{-4}(1+n)^4$ integration roots contribute, by counting a lifted box around this one fixed support and projecting to residues. This counts more than necessary at a seam. Removing the cover weight and using $M_s^{4-k}\le1$ gives the first line. The compact set in this count is just the root support.

Every contributing support also reaches an argument of each other profile. Its diameter is bounded below by the fixed separation. This proves the bound on $r_s^{19}$. The spatial distance of the centers is bounded by the same reach plus the fixed profile diameters. Enlarging $H$ gives the bound on $\rho$. In each of the $3(k-1)$ spatial coordinates the admissible centered integer offsets then lie in an interval containing at most $L(1+n)$ integers, for instance take $L\ge 2H/\ell+2$. Encode these coordinates by their ranks and pad with zeros to 15 coordinates. This is the injection in `ShellData.spatial`. Repeated supports across different tuples are permitted. The argument uses a new application of the fixed-list estimate for each tuple, without replacing absolute sums by evaluations on a sum of profiles.

For $a_{sn}(x)>0$ spend one factor $1+n$ to use $r_s\le D(1+n)r_s^{-18}$. Then
$$
 \sum_{x\in X_d} e^{\rho(x)/2}a_{sn}(x)
 \le K r_s^{-18}e^{-n/2},\qquad K=L^{15}A_0D\,20^{20}.
 \tag{4}
$$
Indeed $(1+n)^{20}\le20^{20}e^n$. The twenty powers pay four integration coordinates, fifteen translation coordinates and the scale gain. By $M_s\ge3^s$, the part with $s\ge t$ is bounded by
$$
 \frac{K}{1-e^{-1/2}}\frac{q^t}{1-q},\qquad q=3^{-9/10}.
 \tag{5}
$$
This also bounds the weighted sum of the absolute extracted coefficients, by the triangle inequality. For a retained start at $t$ versus the physical start, the aligned differences for $s<t$ in **Products** (6), (9) cost the extra $\omega_s=r_s/r_{t-1}$. The same argument gives a sum bounded by $C r_{t-1}^{-1}\sum_s3^{-17s/20}$ there. The tail from $s\ge t$ is bounded by $C r_{t-1}^{-1}$ as well, using $r_s^{-18}\le r_{t-1}^{-1}r_s^{-17}$. This proves the weighted change-of-start estimate $O(M_{0,t-1}^{-1/20})$. It concerns extracted coefficients only.

In Lean, `weighted_shell` proves (4) and `scalar_levels` sums the nonnegative series. `ShellData.total` combines the spatial code and the scale bounds with $\rho=0$. Its `decompose` field uses the triangle inequality after summing shells. The series exists by (4) independently of that field. All these estimates also hold for any subwindow and for the normalized labels below, after adjustment of the fixed constant.

## 3. A rooted bound at either even order forces a vanishing square

Use the $e=0$ physical functional on the same selection, **Sectors** (4)–(6) and **Descent** 146–167. These are additional analytic inputs. In particular
$$
  \omega\Big(\prod_{a\in I}\varphi(f_a)\Big)
      =\int v^{|I|}\,d\mu,\qquad
  \int v\,d\mu=0,\qquad v^2=\xi\quad\mu\text{-a.e.}
 \tag{6}
$$
In (6) each sublist, including one with the spectator, is allowed. The first equality follows by smearing the separated constant function with unit-integral profiles. At this charge the one-point subtraction in **Symmetry** 58–62 is zero. The square is a separate input from Descent. It does not follow from the two-point mean alone. No identification of the older Choquet measure with $\mu$ is needed.

Suppose $\xi\ne0$. Choose either complex square root $c$ and use $Y=\varphi/c$ throughout the tables below. This is a fixed change of external test amplitude. No finite bare parameter or vacuum has been altered. The normalized moments are $m_n=1$ for even $n$ and $m_n=0$ for odd $n$, since $(v/c)^2=1$ almost everywhere. This conclusion uses no count of sectors and no three-dimensional clustering rate.

For a tuple $x$ let $S$ be its follower labels. Write $f(T)$ for the moment on $T\subseteq S$ and $g(T)$ for the same moment including the fixed root. In the square-zero algebra write $A=f+z_0 g$, where $z_0$ is the variable for the distinguished label. Since $z_0^2=0$, the coefficient of $z_0$ in $\log A=\log f+z_0g/f$ is $g/f$. Thus with $f(\varnothing)=1$ it has coefficients
$$
 J(S)=g(S)-\sum_{T\subsetneq S}J(T) f(S\setminus T).
 \tag{7}
$$
In particular the inversion concerns a single series of body one. No nonempty coefficient $f(T)$ is inverted. By induction this is a continuous polynomial in the sublist values. The limiting table $f(T)=m_{|T|}, g(T)=m_{|T|+1}$ has coefficients $P_n$ satisfying
$$
 \sum_{b=0}^n {n\choose b}P_b m_{n-b}=m_{n+1}.
$$
For $n=0,\ldots,5$ these give $0,1,0,-2,0,16$. At any finite cutoff the recursion also gives zero for even $|S|$ by the exact odd-length charge cancellation. Restoring the factors of $c$, the limiting fourth, fifth and sixth full connected coefficients are
$$
                      -2\xi^2,\quad 0,\quad 16\xi^3 .
 \tag{8}
$$

Take $k=4$ or $6$. For any fixed nonempty finite window $X$ the sum of (7) tends to $|X|P_{k-1}$ in the ordered sense by **Limits** and (6). All its sublists use one joint selection. Its modulus eventually exceeds $|X|$. By (2), (5), with $C$ the normalized scalar bound,
$$
  \left|\sum_{x\in X}[I]\log R(x)\right|>|X|-C .
 \tag{9}
$$
Here and below we evaluate $R(x)$ for the list of $Y$ insertions at $x$. A priori the scalar need not converge. Given any $B$, first choose $|X|>B+C$ and only then take the tails in $i,j$. Since the absolute sum on $X_d$ dominates the left side of (9), the whole spatial absolute sum eventually exceeds $B$. The coefficient on a fixed list has no implied error rate in $d$. In particular (9) asserts no lower bound proportional to $d^{3(k-1)}$ at the available onsets.

This proves the contrapositive independently for each even order. A period-uniform rooted absolute bound on these terminal derivatives, on a class including these translates, implies $\xi=0$. With the extra physical inputs of **Application** (2) and its selection, $\xi>0$, giving a source-constrained obstruction. The proof does not use those extra inputs in order to infer the implication. The fifth global coefficient vanishes at every regulator by charge, also after extraction. There is no contradiction with C18. A bound on compact observations is consistent with (9).

The Lean entry point `terminal_obstruction` uses the Bochner integral of $v/c$, eventual local shell data for each fixed window, and ordered convergence of the normalized sublist moments. Apply `iterated_moment` to the two source limits to obtain those hypotheses. One may set the finite arrays arbitrarily before a tuple fits. The proof of (9) uses the modulus of the signed sum, so cancellations between placements within this window are already allowed.

## 4. A sign experiment with no additional divisor

Use one more unit-integral profile in the spare time cell and write $Y_*=\varphi(f_*)/c$. At the same regulators set
$$
 A^{[c]}(z)=A(z,0)+[z_*]A(z,z_*).
 \tag{10}
$$
This inserts $1+Y_*$ once for the entire experiment. Its empty coefficient is exactly one since $\omega_{d,N}(Y_*)=0$ by charge. Thus the divisor is still the original integrated $\mathcal Z$, including when a microscopic empty coefficient is zero. The insertion need not be positive. No remote selector probability or fieldwise quotient occurs.

In the separated chiral limits (10) integrates with weight $1+v/c$, equal to twice the indicator of $v=c$ almost everywhere. Each sign has mass $1/2$ by the zero mean and the square. On this subalgebra every normalized moment in (10) therefore tends to one. Switching the chosen root changes the selected sign. The new root jet tends to zero for every nonempty follower set by (7). This is exactly the response shared by the sectors with that sign on the stated subalgebra. No claim about other fields or about a boundary realization of an individual sector follows.

There is a finite test of the accuracy. At any one tuple let $\delta\le1/2$ bound the absolute deviations of all the ordinary normalized moments on the list, with and without root and spectator, from $m_n$ at their respective degrees. Only even moments through six are needed, since all odd moments including degree seven vanish. For $1\le n=|S|\le5$,
$$
 |J(S)-P_n|\le1024^n\delta,\qquad
 |J^{[c]}(S)|\le 2\,1024^n\delta .
 \tag{11}
$$
For either table let $e$ be the input error, respectively $\delta$ or $2\delta$. Its unrooted entries have modulus at most two and the ideal root coefficients at most sixteen. At size zero the error is at most $e$. From (7) each proper subset contributes error at most $2\cdot1024^{n-1}e+16e$ in the inductive step. There are fewer than 32 such terms and the root error adds $e$. This proves (11). These constants favor a single estimate over all mixed placements. One can sum (11) with separate errors per tuple on the same period. No hypothesis of an error rate is imposed in the limit argument.

The order of extraction in (10) matters. With $W=W_0+z_* W_*$ and $R=R_0+z_*R_*$ in (1), one obtains
$$
 A^{[c]}=e^{W_0}\underbrace{(R_0+R_*+W_*R_0)}_{R^{[c]}} .
 \tag{12}
$$
Consequently $[I]\log R^{[c]}=J^{[c]}(S)-[I]W_0$. Omitting $W_*R_0$ would discard mixed scalar responses. Equations (4)–(5) control the scalar on the right of this last identity. The terminal remainder itself need not vanish at fixed positions.

## 5. Exchange on the same spatial torus

Extend the tables by zero outside $X_d$ when summing their absolute responses. **Limits** 289–324 and 653–690 control the cutoff limits of all sublists used here. There are at most seven nonempty cells with one mark per cell, and all profiles, widths, norms and margins are fixed. The product estimate there is independent of the relative cell locations. The translation correction vanishes on the separated list by §1. Taking the maximum of the finitely many cutoff onsets for all tuples and sublists at a fixed $d$ now gives the same moment bound plus one at all sufficiently large selected depths depending on $d$. Only finiteness at this period is used. The recursion (7) at the six fixed orders thus yields an eventual common bound $M_*$ for the jets, both global and sign-selected.

For every nonnegative summable weight $w$ on $\mathbb Z^{3(k-1)}$,
$$
 \lim_i\lim_j \sum_{x\in X_d} w(x)
 \big( |J^{[c]}(S;x)|+|J(S;x)-P_{k-1}| \big)=0 .
 \tag{13}
$$
The fixed-period limits exist by finite sums. On a fixed finite window apply §3 and §4. The complement costs at most $(2M_*+16)\sum_{x\notin X}w(x)$ on the same tails. This proves (13) and its ordered version. For example, $w(x)=(1+|x|_\infty)^{-p}$ suffices for $p>3(k-1)$ by counting integer shells. The threshold is sharp for bounded weighted absolute sums of the **uncorrected** global or terminal coefficients at $k=4,6$ when $\xi\ne0$. For $0\le p\le3(k-1)$ the partial masses diverge, as the shell at integer radius $a\ge1$ has size $(2a+1)^{3(k-1)}-(2a-1)^{3(k-1)}$. On each fixed window the weighted global sum tends to the plateau times its mass, while the weighted scalar costs at most $C$ by (5). This gives the weighted version of (9). Negative $p$ already dominates the unweighted absolute sum. No sharpness for the sign experiment is asserted.

For the sign experiment the precise condition for unweighted absolute exchange to zero is
$$
 \forall\epsilon>0\quad\exists X\text{ finite}\quad
 \text{eventually}\quad \sum_{x\in X_d\setminus X}|J^{[c]}(S;x)|<\epsilon .
 \tag{14}
$$
Necessity uses nonnegativity. Sufficiency follows by adding the finite-window limit. By (4) the extracted $[I]W_0$ in (12) already has tight tails. Outside $|x|_\infty\le a$ its absolute sum is at most $C\exp[-\max(0,\ell a/H-1)/2]$. Hence (14) is equivalent to tightness of the absolute tails of $[I]\log R^{[c]}$ as well. This equivalence concerns tails only. With (14) one gets a uniform unweighted terminal bound, and the full connected response tends to zero in the unweighted sum. Uniform boundedness alone is weaker than (14). The derivation of (14) for the actual sign experiment is still missing. Neither clustering of a limiting sector nor a bound for a fixed local word proves it.
