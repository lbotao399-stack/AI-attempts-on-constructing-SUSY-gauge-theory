# Individual marked contacts on the original local source

All source keys refer to [SOURCES.tsv](SOURCES.tsv). The result uses only the local rosters and the fixed retained history in Pairs §§1–4. Its proof tracks the unpaired labels separately in that integration. [ContactLocal](../XuGap/ContactLocal.lean) checks the integer bounds, the parity correction and scalar elimination.

## 1. Statement

Fix the selected physical period, a sufficiently large fixed retained level $t$, and a single microscopic physical row $U$ in Pairs §1, including its actual normalization. Take any fixed ordered list $I$ of the sixteen local equation and ordinary columns there, both charges allowed, with their original powers and rank rules. Use smooth compact physical tests and bounded deterministic measured site weights. Keep the retained history from $t$ down, all exterior output coordinates and the one original vacuum denominator. Extra observations of the finer history and transported labels are outside this statement. Put $M=a_0/a_N$.

In Near (2) alone multiply each occurrence of the elementary direction $i$ by a separate commuting parameter $l_i$ and a bounded deterministic weight $b_i(v)$ at the actual end site. Leave Near (1) exactly as written. For the coefficient with physical labels $J$ and all elementary labels $I$, subscript $A$ denotes the coefficient of $\prod_{i\in A} l_i$. Thus $A$ is exactly the set using Near (2). Let $h_A,j_A$ be its equation and ordinary counts. Put
$$
 g(A)=h_A+\lceil j_A/2\rceil,\qquad
 D(A)=g(A)+(j_A\bmod 2).
$$
The subscript $I$ will be suppressed. In particular $Y_{\varnothing,A}$ below still contains the prescribed elementary list. With $P(l)$ the **actual numerical** physical–elementary pair polynomial on the marked row and $\widehat Y=e^{-P(l)}Y$, we obtain
$$
 \begin{aligned}
 \|Y_{\varnothing,A}\|_{\rm TV}&\le C_\epsilon M^{-D(A)+\epsilon},\\
 \|\widehat Y_{U,A}\|_{\rm TV}&\le C_\epsilon M^{3-D(A)+\epsilon},\\
 \|Y_{U,A}\|_{\rm TV}&\le C_\epsilon M^{4-D(A)+\epsilon}. \tag{L1}
 \end{aligned}
$$
The second bound can be intersected with $C_\epsilon M^\epsilon$ by Pairs (1) with these marks. All constants may depend on the finite list. These statements take a signed coefficient before total variation. They do not bound its individual chain diagrams.

Fix a set $B$ of labels prescribed to be unpaired. Sum over all possibilities for the other labels in the original extraction. Allow products of the precise near and away weights of Near (3)–(5) with fixed event level $q$. If $h,j$ are the counts on $B$, then the **raw designated term** tends to zero whenever
$$
                    2h+j\ge9 .                                      \tag{L2}
$$
After removing its contribution from the actual $P(l)$ with the actual elementary complement, $2h+j\ge7$ suffices. Either strict regime gives $O_\epsilon(M^{-1+\epsilon})$. For example the raw term with four prescribed local equations and one prescribed ordinary label vanishes. With $A$ exact, three equations and one ordinary label already give $D=5$. The distinction matters when an additional ordinary label can be unpaired. These are sufficient conditions, with no new subtraction prescribed.

## 2. The split at the fine end

Here is the extension of the integration estimates needed for the marks. Work in the ordered exterior algebra. The $l_i$ can be evaluated at zero and one for a cost $2^{|I|}$ in coefficient extraction since each label occurs once. In Pairs §2, step 1, the direct shifts acquire their own $l_i b_i(v)$. In step 2 the centered letters acquire their factors and the scalar pairs keep the original two site weights. In step 3 each fine adjoint has the same extra factor as its output multiplication. This classification occurs after the combined equation correction. No new equation self form enters. The adjoints stay in the left list, so the identity at Pairs lines 170–195 is unchanged also on saturation components.

For clarity, write $H,J_o$ for the *total* equation and ordinary counts on one block, $n=H+J_o$. They include any elementary labels in scalar pairs. No factor $l_i$ has been attached to those pairs. In Pairs lines 234–278 the held-link change of variables acts on the union of the same windows. Only the bounded deterministic profile of a direct hit, adjoint or centered letter has changed. It is held fixed at that end even on a failed force. The bound on a scalar input still uses $M^{-3H/2-5J_o/2}$, and the signed physical singleton has no marks. The startup powers and support reserves therefore remain identical. Subsequent joins only add the label counts, preserving Pairs (2). There is no use here of a physical theorem with independently changed scalar covariances.

In the notation $Y=e^S Y_t$ of Pairs §4, retain the original normalized terminal measure in $Y_t$. For $k=0,1$ physical occurrences on a sublist its exponent in $M$, always up to an arbitrarily small loss, is bounded by
$$
            \min(k,n)-H-2J_o \le k-D(A).                         \tag{L3}
$$
This is the first inequality of Pairs (4), before weakening the bound. The same bound holds for the vacuum evaluation of $Y_t$, a scalar functional of norm at most one. For a nonconstant numerical block of $S$ the corresponding bounds of Pairs (5) are
$$
 \begin{array}{ll}
 k=0,\ n\ \mathrm{even}: &-n-J_o+\max(0,4-n/2),\\
 k=1,\ n\ \mathrm{odd}: &1-n-J_o+\max(0,4-(n+1)/2).
 \end{array}                                                      \tag{L4}
$$
There is no odd numerical block. Such estimates apply to each sublist by the same proof, with finitely many intermediate losses selected in advance.

## 3. Removing spurious pure equation powers

Let $S_0$ denote the part of $S$ with no physical row. Write $V,V_t$ for the vacuum readings of $Y,Y_t$ after omitting the physical row, preserving all elementary variables and marks. These are even scalar polynomials with constant one. At the original fine end an equation label marked in (2) can occur only in the output multiplication when the physical slot is absent. The vacuum sets all output coordinates to zero. Thus $V$ has **no marked equation**. Its unmarked elementary labels occur in scalar pairs from (1). Consequently each monomial of $V$ has an even number of marked ordinary labels. The same two restrictions hold on its finite formal logarithm.

Since $V=e^{S_0}V_t$, compute $\log V=S_0+\log V_t$ in this finite even algebra. Focus on a coefficient allowed by the two restrictions.

* At $n=2$, $(H,J_o)=(0,2)$ costs $M^{-1+\epsilon}$ by the first line of (L4). This is the reason two ordinary labels cannot each be given a full power in this argument. For an unmarked mixed pair use the actual $B$ of Pairs §1, bounded by Table §4. For two equations the vacuum value vanishes. At two labels the logarithm agrees with the original number.
* If $n\ge4$, the first line of (L4) is at most $-J_o$. Every product from $\log V_t$ has exponent at most $-H-2J_o$ by (L3) before the weakening. Both bounds pay the required $j_A/2=D(A)$.

It follows by finite exponentiation that $V$ costs at most $M^{-D(A)+\epsilon}$ on each coefficient. Now use
$$
                           e^{S_0}=V V_t^{-1}.                    \tag{L5}
$$
For $V_t^{-1}$ use the finite geometric expansion and (L3) with $k=0$. On a disjoint product the active counts add and $D(A\cup A')\le D(A)+D(A')$. Indeed an odd and an odd ordinary count save three powers on joining, with equality of the costs in the other parity cases. This proves the same estimate for (L5) on **all** coefficients, including those with marked equations. Multiplying by the pure $Y_t$ proves the first line of (L1). This inversion acts only on an even numerical series with constant one. There is no division by the weight on a gauge field or by a fermion eigenvalue.

## 4. The physical row and the original inverse

Write $S_1$ for the part with one physical occurrence. Its products with itself and with $P(l)$ vanish because the same odd source repeats. Each pair in $P(l)$ necessarily marks its one elementary partner, even when that partner is ordinary and the centered contraction contributes. The two-label scalar of $S_1-P(l)$ is minus its terminal vacuum evaluation by Pairs lines 347–354. It has exponent at most $-J_o$. The raw number in $S_1$ has exponent $3$ on an equation and $2$ on an ordinary label by (L4). For $n\ge3$ odd the second line of (L4) is at most $3-D(A)$. At $n=3$ it is $-J_o$, at $n=5$ it is $-3-J_o$, and for $n\ge7$ it is $1-n-J_o$.

The coefficient with the physical variable in $e^{-P(l)}Y$ is therefore given by
$$
      e^{S_0}\big((Y_t)_U+(S_1-P(l))(Y_t)_{\varnothing}\big).
$$
Apply (L3), (L5) and subadditivity. Restoring the single actual numerical pair costs at most $4-D$ on its two labels. This proves (L1), including the raw statement. The $M^\epsilon$ improvement for the subtracted expression also follows from Pairs (6). Its pure equation pair is zero and its mixed elementary pair is unchanged even after marking, since a marked equation cannot survive the elementary vacuum. These are precisely the small-block cancellations used there.

To pass to (L2), take the indicated finitely many marked sets $A\supseteq B$ and use $D(A)\ge g(A)\ge g(B)$. For fixed $q$ the near or away multiplier depends jointly on the root and the marked sites. Expand this **smooth periodic multiplier** into its Fourier series before applying the bounds. Root frequencies cost a fixed polynomial in the physical test seminorms, site phases have modulus one, and each Fourier coefficient decays faster than every fixed polynomial. The series is absolutely summable with those costs. Fixed central differences of the test use the next derivative on the same smooth multiplier. This is the tensor argument in WardLimits §3 without imposing separation on the measured sites. The weights on the two members of each scalar pair are still the original ones. The diagonal plateau, the complementary coefficient and the original shuffle are preserved. A finite sum of these terms is legitimate at this fixed level. No uniform bound in $q,t,d$ is asserted.

## 5. Sharp location of the leading physical pair

For one physical row let $A$ be fixed and multiply by $a_N^3$. For $A=\varnothing$ use the $M^\epsilon$ bound since no physical pair can be selected. For $A\ne\varnothing$, in addition to the same subtracted bound, any restored ordinary pair contributes $O_\epsilon(M^{-1+\epsilon})$ after scaling. An equation pair leaves a complement with exponent $-D(A\setminus\{i\})$. Thus the only possible leading term has $A=\{i\}$ with $i$ an equation. Its precise multiplier on the retained history is
$$
     \operatorname{sgn}(U,i;I)\,a_N^3 P_{U,i}\,
         Y_{\varnothing,\varnothing}(I\setminus\{i\}) .           \tag{L6}
$$
Here the two empty subscripts mean no physical position and no unpaired position. This elementary coefficient uses all actual unaltered scalar entries multiplying the unmarked output. It is uniformly bounded in retained variation. Indeed the full elementary coefficient has the bound of Complement (1) upon projection, and all terms with nonempty marked set are $o(1)$ by (L1) applied with unit weights. The empty marked coefficient is their difference. One may therefore use an $o(1)$ error in a **scaled** pair number on this complement. One may also restore the full elementary complement at that scale whenever the scaled pair is bounded.

We use the centered version of the elementary bound throughout. If starting from the raw output in Element (1), remove $Q=\zeta^TB_tC^{-1}B_t^T\zeta/2$ by multiplying by $e^{-Q}$. At fixed $t,d$, $\|e^{-Q}-1\|_{\rm op}\le C_{\delta,t,d}a^{1-\delta}$ for $0<\delta<1$, by Element (3). Complement (1) therefore gives the same bounds for the centered choice. Keep both mixed output incidences. This conversion concerns the bounded elementary coefficient before restoring any divergent multiplier.

For a singleton prescribed in (3)–(5) of Near, the other terms in its complement have the preceding small bounds even with the fixed-level multipliers. A short proof bypasses any continuity assumption on marked numerical limits. In (L6) there is only one unpaired end left. For a linear slot at the root its bump is evaluated at zero. For a grouped chain the region where this evaluation differs from its plateau requires a chain of length at least $c_q/a_N$. The polynomial costs in Pairs §5 are paid by its exponential tail. In particular the endpoint with the positive near bump has exactly the unmodified leading coefficient and the inverse or forward sign specified by Near. This proves the leading assertion also for the true singleton at fixed $q$.

The next note [CLOVER.md](CLOVER.md) computes this coefficient for the original curvature and gauge-equation rows. No finite part follows by dividing the displayed errors by $a_N^3$.
