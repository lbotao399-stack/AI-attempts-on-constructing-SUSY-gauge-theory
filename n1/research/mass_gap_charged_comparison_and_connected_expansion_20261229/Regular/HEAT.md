# Heat comparison with quantitative estimates at the two endpoints

This revision of Sprint22 PROOF 69–100 keeps all elementary heat cuts. It reduces the quantitative comparison needed for the initial tile and gives an explicit way to combine its delay with return to the microscopic birth.

## 1. The two normalized readings

At the masked birth $t$, put $f=e^{-u_t}\mathcal H_t$, $d_f=\int\langle\Omega,f\rangle$ and define $\widetilde f,d_{\tilde f}$ with the heat fit's own constants. The shared reference measure is a probability and $\|\Omega\|=1$. For $d_f>0$, real $d_{\tilde f}$, and $\Delta=\|f-\widetilde f\|_\infty\le d_f/2$,
$$
 |d_{\tilde f}-d_f|\le\Delta,\qquad
 d_{\tilde f}\ge d_f/2,\qquad
 \left\|\widetilde f/d_{\tilde f}-f/d_f\right\|_\infty
   \le\frac{2\Delta}{d_f}\left(1+\frac{\|f\|_\infty}{d_f}\right).
$$
Subtract the densities first with common denominator $d_{\tilde f}$, then correct the divisor of $f$. This proves the arithmetic of Gram Division (2). Positivity of the heat form alone would allow a zero vacuum.

The bound of AP Radius (3) is for the two **unmarked** densities. To reach (4) there, use the same physical insertion operators on each at $t$, and the respective lower kernels and rows. In particular, if the normalized densities are bounded by $U$ and differ by $\Delta_*$, the insertion sum is $P$, the conditional kernels differ by total variation norm at most $v$, and each of $k$ contracting output rows differs by at most $\xi$, telescoping costs at most
$$
 P\{\Delta_*+U(v+k\xi)\}.
$$
Here the variation norm is the supremum against scalar tests bounded by one. For the row term, change one row in each alternating product, using the product-of-row-norms bound on each term. Conditional probability kernels have norm one. The constants in Gram Division 99–149 and AP Radius 284–340 give $P\le e^{C V_t}$, $v\le C V_t r_t\,2^{-(N-t)}$, $\xi\le C 2^{-(N-t)}$, and at most $C_{\mathcal B,s}M$ auxiliary rows for $M$ tiles. Gram Trajectory 8–13,165–200 gives $r_t=x_t/(1+\log x_t)^{30}$ and the geometric agreement of the two fits. Its lines 149–163 keep the physical mass at zero even though the comparison mass can differ. For fixed observing data $s,\mathcal B$, $M\le V_t$ and $x_t\ge1$, polynomial factors are absorbed by increasing $C'$ in
$$
 \eta=2^{-(N-t)}e^{C'(1+x_t+w_0)V_t}.                          \tag{1}
$$
No independent estimate on each tile can replace the joint absolute insertion bound.

## 2. Deriving the cuts on the stated source class

Take the buffered, gauge-invariant, definite-parity tile words and their signed copies from AP Radius 168–218. For a component one first uses the local gauge average specified there. At each boundary the odd blocking factor puts the link plane on all finer grids. Move the minus seam to the exit and include its sign on every open row. The transverse minus seams are common to the two halves. Buffer 30–48,56–92,115–134 pulls each **whole** half back with one draw per shared argument. The separated dependency cones factor conditionally on the finer links. Inside a half, overlaps and repeated tags keep their joint draws. Plane (6) gives a Gram limit on these pullbacks and opposite parities pair to zero. The sampler covariance and signed placements used to change axes are in AP Transfer 21–74, Spin Repair 20–119 and AP Hierarchy 166–227.

The two-profile preimage is at a single site and the scalar jets are at a single common point. Neither crosses the strict halves. For $b_I$ odd labels the ordered conversion is $i^{b_I}(-1)^{b_I(b_I-1)/2}=i^{b_I\bmod2}$. In the multiplicative convention a two-odd-label preimage carries $i^2=-1$. Gram Current 132–221 gives the reversal rule, including auxiliary permutations. Thus rearranging the two halves changes the modulus by no factor. Pull back the negative half by the inverse reflection and call the resulting half words $F,G$. For equal parities apply Cauchy–Schwarz to the Gram limit at the same positive heat vacuum. For unequal parities the left side vanishes. In either case
$$
 h(x)^2\le h(y)h(z)
$$
for the heat modulus $h$ on the two reflected children. Coefficient scaling by a fixed divisor per occupied tile preserves the inequality, since $2n(x)=n(y)+n(z)$ for occupation number $n$. This derivation depends on the cited physical pullback and signed symmetry results. The Lean predicate `HeatCuts` retains the resulting inequalities, without constructing the pullback.

## 3. A smaller set of quantitative hypotheses

Let $M=(2m)^4$ with $m\ge1$. Consider a family closed under the required cuts, with $h\ge0$, $h\le1$ on empty masks, and some finite common upper bound $U_{d,N}$ on the family at this fixed experiment. Suppose only that $h\le F$ on **full** masks, where $F\ge1$. Then
$$
                         h(x)\le F^{n(x)/M}.                    \tag{2}
$$
Indeed take $K=(\log F)/M$. The count identity and arithmetic-geometric mean give $2W(x)\le W(y)+W(z)$ for $W=h e^{-Kn}$. On one axis let $S$ be the supremum of $W$ on the current family. If $S>1$ and constant words have $W\le1$, cut immediately before a run of length $0<k<2m$. One child has a cyclic run of length $2\min(k,m)>k$. A bound $A<S$ for longer runs gives the common bound $\max(1,(A+S)/2)<S$ at this length. Descend from $2m$ to one to contradict the supremum. Apply this implication to the four axes, retaining constancy on earlier axes since it is inherited slab by slab. The terminal masks are empty or full, where $W\le1$. This proves (2) for every decorated starting state. Rotation here locates the cut on the mask and never equates two readings.

In Lean terms, `reflected_axis` already has separate parameters $K,U$. In `heat_occupation` lines 76–83 use $U_{d,N}$ as the bound for all four appeals. Only line 118 needs the full-mask estimate. There is also a direct reduction to the **unchanged** theorem. Put $c=\log\max(1,U_{d,N})$ and apply it to
$$
 h'(x)=h(x)e^{c n(x)},\qquad K'=K+c .
$$
Occupation conservation preserves all cuts. For a full mask the bound is $F e^{cM}=e^{K'M}$. For a nonfull mask the integer inequality $n\le M-1$ gives $h'\le e^c e^{c(M-1)}\le e^{K'M}$. The empty condition is unchanged. Dividing the output by $e^{cn(x)}$ proves (2), with no residual dependence on $U_{d,N}$.

For fixed AP Radius words the qualitative bound follows already from the finite heat integral, a positive divisor and bounded rows and coefficients on the finite grid. Reflections only translate, reverse, conjugate, apply the finite spin lifts, or relabel identical copies. Treat any local gauge average as an integral of norm-preserving transforms. The number of factors is bounded by the total tiles times the fixed word size. This gives a possibly very large common bound at this fixed $d,N$, independently of the number of cuts. Equivalently the original all-array bounds supply it. No quantitative estimate uniform in $d,N$ is needed for partially occupied descendants.

For a single occupied tile $x_0$, let $p$ be the scaled physical reading and $h$ the modulus of the scaled heat reading. Assume the physical bound $e^{CM}$, $C\ge0$, and comparison error $\eta_F$ only on all reachable full arrays, and comparison error $\eta_1$ at $x_0$. Then (2) with $F=e^{CM}+\eta_F$ gives
$$
 |F_N|\le R + D\left[\eta_1+(e^{CM}+\eta_F)^{1/M}\right],       \tag{3}
$$
where $|F_t|\le D|p(x_0)|$ and $|F_N-F_t|\le R$. In particular even $\eta_F\le e^{CM}$ costs at most $2^{1/M}e^C$ in the bracket's second term. An upper bound on the full **heat** readings themselves also suffices. A comparison only at the initial tile, without any such bound on full arrays, does not give a common per-tile constant.

## 4. Delay, coefficient extraction and microscopic return

Here $M=(n_0d/b)^4$ for the power-of-three tile side $b a_0$, and $V_s/M=(bL^s)^4$. Thus $C=C_s(bL^s)^4$ is independent of period. For $k$ specified labels use weight $1/k$ separately in each tile, with fresh copies and the actual ordering. Dividing each occupied copy by $D=(8k/r)^k$ selects one coefficient of the weighted array, with $D=1$ at zero labels. For the pair $D=(16/r)^2$. There is no independent integration of replicated words.

Set $y=x+N\ell,\ t=\lfloor\log(\log y)/(8\log L)\rfloor_+$, $a=1+x+w_0,\ J=C'V_0$. With $L\ge2,\ \log y\ge1$, one has $1+t\le L^{4t}$ and $L^{8t}\le\log y$. Hence for $w\ge0$
$$
 J(a+t\ell)L^{4t}+w+t\log2
 \le [J(a+\ell)+w+\log2]\log y .
$$
At fixed period and fixed $w$, the latter is eventually at most $N\log2$ since $\log(x+N\ell)=o(N)$. Then $t\le N$ and (1) is at most $e^{-w}$. For the separate division onset choose the corresponding constant in Gram Division 73–91 and a margin of at least $\log 2$. Impose $s<t<N$ and all geometric and floor onsets as well.

One can retain the volume factor more precisely. If the level-zero floor is $D_{i,N}\ge e^{-w_{i,N} V_0}$, $w_{i,N}\ge0$, AP Radius (2) gives
$$
 d_f^{-1}\le
  \exp\left\{w_{i,N} V_0+C(1+\log x_t)V_t\right\}.
$$
Inserting this directly in §1, the division onset and comparison error are both controlled using the price
$$
 A=C_1\left[(1+x_t)V_t+w_{i,N}V_0\right],
 \qquad \eta\le 2^{-(N-t)}e^A .
$$
Indeed each inverse contributes one $w_{i,N}V_0$, there are at most two, and the other factors cost $e^{O((1+x_t)V_t)}$. Taking the same enlarged $C_1$ in the onset, it suffices that $2^{-(N-t)}e^A\le1/2$. This uses the pre-division estimate Gram Division (1) and the joint insertion, kernel and row estimates wherever they hold. With fixed starting data and $N\to\infty$, $A=O(V_0[(1+\log\log N)\sqrt{\log N}+w_{i,N}])$. A bounded deficit therefore permits exponentially small comparison error for $V_0(1+\log\log N)\sqrt{\log N}=o(N)$. With the finite-depth floor of DENOMINATOR (2), $V_0\log(N+1)=o(N)$ suffices, since $i=\log_3 d$. The latter estimate only prices the comparison. The additional $w_{i,N}V_0$ in the direct bulk bound, divided by $M$, can still grow like $\log N$ on these depths.

For the microscopic return use **one list** and the bound $C_{d,s,\mathcal B} L^{-(t-1-s)/20}$ at summed radii from AP Radius 413–429, including incident subtractions. A sufficient additional condition is
$$
 t\ge 1+s+\left\lceil40\log_L\max(1,C_{d,s,\mathcal B})\right\rceil .
$$
It gives the residual $L^{-(t-1-s)/40}$ in the summed norm. A specified coefficient costs its inverse weight at the radius where this estimate holds. For example at radius $\eta_0>0$ and weights $1/k$ this costs $(k/\eta_0)^k$. Keep this conversion separate from $D$ in (3). Every fixed integer lower bound $t\ge T$ is achieved once $x+N\ell\ge\exp(L^{8T})$. For a diagonal take the finite intersection for all prior periods and classes as in DENOMINATOR §4.

For completeness, with both comparison errors at most one the bracket in (3) is at most $1+2^{1/M}e^C$. At radius $\eta_0\le r/(16e)$, the masked-birth degree sum costs at most twice this bound per coordinate monomial. Indeed $\sum_{|I|=k}\prod_{i\in I}q_i\le1/k!$ for $\sum q_i\le1$ and $k^k/k!\le e^k$ by the exponential series. The number of exterior coordinate monomials through a fixed level is at most two to the number of coordinates, as specified in Spin Repair 121–137. Apply the summed microscopic return separately. The estimate concerns the AP Radius source class. In particular applying (3) to a difference divided by a small cutoff gain requires the corresponding scaled full-array bound and scaled return.
