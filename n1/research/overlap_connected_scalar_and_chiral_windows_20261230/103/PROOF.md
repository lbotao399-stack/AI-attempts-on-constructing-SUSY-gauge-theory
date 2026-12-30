# Sharper ultraviolet tails for the same integrated marked functional

The sources named below are pinned by [SOURCES.tsv](SOURCES.tsv). This is a deduction from the analytic estimates of **Linear**, **Inverse**, **Tests** and **Connected**, with their full regulator hypotheses. The finite recursions, physical exponent balance and quotient identities are formalized. The analytic estimates on the actual regulator remain inputs.

## 1. Statement

Fix the order of constants of Components 15–36. Use the spin character and fitted family of AP Target 31–68. Write $d=3^i$, $L=3^{k_0}$, $n_0=32\cdot3^{j_0}$, $a_s=(n_0 L^s)^{-1}$, $V_s=(d/a_s)^4$. The auxiliary history has **N** steps from $N$ down to zero. Its physical depth in individual factors of three is $k_0 N$. A measured tower with $3^J\le d/(32a_N)$ can extend to $J=i+j_0+k_0N$. It has different maps. Keep the same unmarked fit, all signs, packing entries and masks, and the same external coefficients including the microscopic pair prescription of Collision (6)–(9). The physical orientations in this statement are those of Inverse (6). Section 3 of [AUDIT.md](AUDIT.md) treats a prescribed bare direction.

Choose $0<\epsilon\le 1/100$ before choosing sufficiently large $L$. Put
$$
 q=L^{-\epsilon},\qquad \alpha=\tfrac12-2\epsilon,
 \qquad r_{s,j}=r q_j L^{\alpha s},\qquad \sum_j q_j\le1,\quad q_j\ge0.
$$
The weights in this proof are for estimation alone. They do not enter the construction of the matrices, the columns, the profile tests, the scalar subtraction or the physical source. A fixed small $r$ works at every depth and period in the analytic hypotheses.

**Claim.** At these enlarged radii the full nonscalar marked input has rooted cost $O(rq^s)$. The extracted scalar of degrees at least two has rooted cost $O(r^2q^s)$. At physical radii $r q_j/8$, for profiles supported in one fixed box with the four derivative bounds of Scalar, the sum of absolute costs of the original subtracted scalar in degrees at least $k\ge2$ obeys
$$
 \sum_{t\le s<N}\|[W_s-W_s^{\rm loc}]_{\ge k}\|_{\rm phys}
 \le C_B r^2\frac{L^{-g(k,4)t}}{1-L^{-g(k,4)}},\qquad
 g(k,m)=\epsilon+\alpha k+9m/10-4.                         \tag{1}
$$
Here $m$ is the first unpaid **profile** Taylor order, independent of the number of gauge derivatives. At $\epsilon=1/100$, (1) gives $g(2,4)=57/100$, improving $11/25$ in Scalar (5). The gains for $k=4,5,6$ are $153/100,201/100,249/100$. The constants are independent of depth, side and number of labels, and may depend on the initial mesh and the chosen exponent. No endpoint at $\epsilon=0$ is asserted.

## 2. The two directions of the pair recursion

Write costs in the norm Connected (1) including **all** derivatives through six on regular entries and only the prescribed values on exceptional entries. The child-to-parent map sums all $L^4$ children, while the columns of Inverse (1) average them. Use the same linear operation, alignment on a common ball and measured profiles throughout. Inverse 109–117 proves the stronger intermediate bound $\|M_s^{-1}\|\le 2 L^w$. Increase $L$ so $2\le L^\epsilon$. Tests (4)–(6) still use those matrices in the same order. They keep both arguments of a diagonal insertion at the same original site. Consequently
$$
 J_s\le j q^s,\qquad j=C_J r,
$$
where from now on symbols for the arrays in inequalities denote their nonnegative costs. The worst exponent is $4-7/2-\epsilon-\alpha=\epsilon$. This step already includes every inverse through level $s$. At the bare end use the raw flag payment in Insertions 192–227. Connected (2)–(3) and Collision 36–43 allow a common positive loss $p_s q^s\le P$ after enlarging it for the fixed projection constants. The growth bound follows since $\log(1+b_{s+1}+S_{x_{s+1}})=o(s)$ at fixed parameters. The chosen radius is an upper bound on the radius used in the output estimate at the next coarser level.

First run Collision (4) from $N$ downwards. Let $Z_s$ be the cost of its removed **pair** reading, unrelated to the vacuum or the fitted wave. Put $Z_N=Q_N=0$. The two linear transfer factors after the radius change are bounded by
$$
 C L^{1-9/10-2\alpha}=C L^{-9/10+4\epsilon},\qquad
 C L^{1/2-2\alpha}=C L^{-1/2+4\epsilon}.
$$
Use the zero constant reading on the even complement and the odd estimate without subtraction. Both factors can be taken at most $1/2$. Thus
$$
 Q_s+Z_s\le Q_{s+1}/2+p_s J_{s+1}^2\le 2Pj^2q^s.
$$
The second inequality is backward induction using $p_s J_{s+1}^2\le Pj^2q^s$. For this quadratic birth one can use the homogeneous bound (3) directly.

Now run **upwards**. The signed coordinate at a child is $L^{-4}M_s^{-1}(v_s-z_s)$, with $M_s$ the even matrix. In the enlarged norm its per-child factor is at most
$$
 L^{-4+3+\epsilon+2\alpha}=q^3\le q/2 .
$$
With $V^{\rm pair}_0=0$, this gives $V^{\rm pair}_{s+1}\le(q/2)(V^{\rm pair}_s+Z_s)$, hence $V^{\rm pair}_s\le 2Pj^2 q^s$ by forward induction. Equivalently, an ancestor at distance $a$ contributes at most $2Pj^2q^s q^{2a}$. The full pair array is $Q_s+D_s v_s$, so its cost satisfies
$$
 H_s\le(1+D)2Pj^2q^s,\qquad D\ge\sup_{s,o}\|D_s^o\|.
$$
The plus sign in the cost estimate only majorizes the signed recurrence. No intermediate $D_s v_s$ or its future scalar has been deleted. The inverse in the child formula acts on every ancestor in chronological order, as required by Collision (7).

## 3. Closing the remaining degrees

For the sum $G_s=J_s+H_s+R_s$ of the three costs take
$$
 2Pj\le 1/2,\qquad (1+D)2Pj^2+8Pj^2\le j.
$$
These hold by decreasing $r$ after all other constants. Begin with $R_N=0$. If $G_{s+1}\le 2j q^{s+1}$, then $p_sG_{s+1}\le 1/2$ and the full nonlinear estimate is legal. At degrees at least three the linear multiplier is at most $C L^{1-3\alpha}=C L^{-1/2+6\epsilon}\le1/2$. Therefore
$$
 R_s\le R_{s+1}/2+p_sG_{s+1}^2\le8Pj^2q^s,\qquad G_s\le 2j q^s .
$$
This includes products of the inserted pair with a current. The scalar of degrees at least two obeys
$$
 W_s^{\ge2}\le B(H_{s+1}+R_{s+1})+p_sG_{s+1}^2
 \le \big[B((1+D)2Pj^2+8Pj^2)+4Pj^2\big]q^s,                  \tag{2}
$$
where $B$ absorbs $C L^{1-2\alpha}$. It need not contract. Degree one is removed exactly as in Scalar 40–51. The finite recursions above are the input and theorems of [Sprint103Collision](../XuGap/Sprint103Collision.lean). No estimate on an integrated quotient was used in (2).

## 4. After physical evaluation

Use the actual entry and its recorded support with cover number $n$. For a short lift about Scalar's central microscopic point subtract the terms of **total** profile order below $m$, $1\le m\le4$. For a long entry subtract zero. For $m=0$ just take the original value. Sequential expansion, stopping at the first remainder, yields at degree $b\ge k$ the evaluation price
$$
 C(1+b)^m 2^{-b}(1+n)^m L^{-9ms/10} L^{-\alpha b s}.
$$
Indeed an argument of paid order $j$ costs $C(1+n)^j\rho_s^j$ in the Lipschitz test norm, with $\rho_s=L^{-9s/10}$, by the value and first derivative Taylor estimates. The stopped branches are indexed by weak compositions of $m$ into $b$ parts. Untouched arguments stay inside the original test set with the factor four in the radius of Scalar 126–136. For a long support $(1+n)\rho_s$ is bounded below. Thus the bound applies in both cases, including $m=0$. The supremum of $(1+b)^4 2^{-b}$ is finite and no sum over label choices is needed beyond the one in Connected (1).

At each $n$ there are at most $C_B n_0^4 L^{4s}(1+n)^4$ possible roots of nonzero evaluated entries, by counting lifted coordinates before projection. Keep the root cost (2) inside this count and strip its weight $e^{2n}$. The cover sum is bounded by a constant times $\sum_n (1+n)^8 e^{-2n}$. This is exactly the role of Sprint22LocalizedCover, including its support condition on the evaluated fee alone. The resulting bound at scale $s$ is
$$
 T (L^s)^4 (L^{-9s/10})^m (L^{-\alpha s})^k W_s^{\ge2}.
$$
Here $T$ absorbs the initial mesh, the profile constants and the summed cover moment. This supplies the localization premise in [Sprint103PhysicalTail](../XuGap/Sprint103PhysicalTail.lean). Its theorem `physical_tail` combines (2) with the exact exponent and the sum on $[t,N)$.

There is a further consequence for the **same entries**. The following sufficient orders also give a summable estimate for each indicated tail.

| Minimum exterior degree | First unpaid profile order | Gain at least |
|---:|---:|---:|
| 2 | 4 | 0.57 |
| 3 | 3 | 0.15 |
| 5 | 2 | 0.21 |
| 7 | 1 | 0.27 |
| 9 | 0 | 0.33 |

Thus the difference between these shorter prescriptions and the original prescription is itself bounded by a summable series of local scalar terms, by subtraction of the two remainders. In particular at degree nine and above even the unexpanded scalar is summable. This does not set the finite local difference to zero or change the physical subtraction convention.

## 5. One integrated vacuum and connected coefficients

Work in the commutative algebra of total-even coefficients of the finite ordered source algebra, with the exterior signs already evaluated. A single positive-degree monomial $w$ has $w^2=0$. For its degree derivation $E$, $Ew=(\deg w)w$. Let $M$ be the integrated numerator before multiplying by a selected group of scalar factors, $Z=M_{\varnothing}\ne0$ the one integrated vacuum, and $F=M/Z$. Its inverse is the finite geometric polynomial in $-(F-1)$ because the label list is finite. With all scalar entries collected by monomial, let
$$
 P=\prod_i(1+w_i),\qquad P^{-1}=\prod_i(1-w_i).
$$
The monomials need not be disjoint. The products are exact exponentials of the summed scalar and its negative. For a countable entry expansion first collect the finitely many coefficients using (1). The product rule and $(Ew_i)w_i=0$ give
$$
 (E(PF))(PF)^{-1}-(EF)F^{-1}=\sum_i Ew_i .
$$
[Sprint103CommonVacuum](../XuGap/Sprint103CommonVacuum.lean) proves this identity with both occurrences of $Z$ explicit, plus the geometric inverse. In characteristic zero the finite logarithm on the positive-degree ideal has Euler derivative $(EF)F^{-1}$, by differentiating its finite series. The last power vanishes since differentiating $(F-1)^d=0$ gives $d(F-1)^{d-1}EF=0$. Dividing a positive-degree coefficient by its degree gives exactly the change in the connected coefficient.

In particular the change in the connected functional from retaining the scalar remainder on $[t,N)$ is bounded by (1), **without** a factor depending on $V_0$. All other terms and the vacuum are held fixed in this comparison. This is not a comparison between separately fitted cutoffs. The absolute estimate for the complete quotient still has the form of Scalar (7), $\exp\{C_B' r^2+(M_{\rm abs}+w_0+C K r)V_0\}$. The original selected lower floor holds after a period-dependent onset. Establishing an unconditioned volume estimate for the rest of the connected logarithm requires additional terminal information.

The formal interface [Sprint103ConnectedTail](../XuGap/Sprint103ConnectedTail.lean) takes the finite list of collected monomials, the scale of each, the two inverse identities and an additive coefficient reading. Use the reading that kills the constant and divides each retained homogeneous component by its positive degree. Its output may be the vector of ordered coefficients with the weighted sum norm, discarding any zero-weight labels. Grouping by level and applying the triangle inequality gives precisely the localization premise from §4. The conclusion bounds the norm of the **difference** of the two connected readings. The hypotheses do not include an estimate for the inverse of the marked polynomial.
