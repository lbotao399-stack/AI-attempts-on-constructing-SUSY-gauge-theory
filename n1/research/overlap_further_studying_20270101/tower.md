# A rank bound for all weights

Assume the physical filtration, the first-page ray bound and the chiral square action of R/condensate.md. Use the two-point multiplication of [filtered.md](filtered.md). In fact the rank bound itself needs only a filtered chain lift $L$ of multiplication by $S$ such that $L^2=\xi$ on final cohomology, with $\xi\ne0$. The binary sphere supplies this lift, since on closed inputs its limit agrees with R/condensate.md §3 after inclusion into the directed union. One can see the agreement by increasing the order of the binary expansion and averaging the direction-independent limit in that proof. Alternatively (1) in [weight-four.md](weight-four.md) supplies the square directly.

Fix left weight $n$. Let $E$ denote the associated graded cohomology, $d$ the first lowering map and $E'=H(E,d)$. Write $H$ for the final cohomology at $n$, with the induced filtration. All these spaces at a given weight are finite dimensional by the ray bound. Put $S_0$ for the symbol of $L$ on each page. It shifts $(N,r)$ by $(2,2)$.

**Rank theorem.** At every weight
\[
 \dim H=2\operatorname{rank}(S_0\mid\operatorname{gr}H)
       \ \le\ 2\operatorname{rank}(S_0\mid E'_n)
       \ \le\ 2\operatorname{rank}(S_0\mid E_n).
\]
More precisely, the number of final pairs starting at grade $N$ equals the rank of $S_0$ from $N$ to $N+2$ on the final page. In particular it is bounded by the rank of that arrow on any earlier page.

*Proof.* On the surviving grades use the increasing filtration indexed by $N=2\beta/3$. At fixed $n$, charge fixes $N$ modulo four. Homogeneous lifts of a graded class always exist at that charge by the finite symmetry projection. Both $L$ and $L^{-1}=\xi^{-1}L$ raise the filtration by at most two. Hence $S_0^2=0$. Let $x$ be a homogeneous element of $\ker S_0$ at grade $N$ and $v$ a lift. Then $Lv$ has filtration strictly below $N+2$. Its charge forces filtration at most $N-2$. Thus $\xi^{-1}Lv$ at grade $N-2$ maps to $x$ under $S_0$. This proves exactness of the whole symbol sequence on the final page, including its ends. Rank-nullity gives the equality. Successive pages take invariant kernels modulo invariant images, so ranks in each arrow cannot increase. For the passage to the final page one needs only the adjacent weights of the fixed $n$ and their finite filtration support. $\square$

This proof uses the charge congruence twice. Invertibility without the prescribed filtration width and charge shift does not imply exactness of the symbol sequence.

## A sufficient test on the first lowering map

Use the product on $E$ and suppose $dY=\kappa X$, with $\kappa\ne0$. For every $d$-cycle $a$,
\[
                         Xa=\kappa^{-1}d(Ya).
\]
Consequently a sufficient condition for vanishing at a positive weight is
\[
  S_0(\ker d\cap E_n)\ \subseteq\
        X(\ker d\cap E_{n-2}) + (\operatorname{im} d\cap E_n). \tag{1}
\]
For a negative weight use the zero space. Only the action on cycles is required. In fact, by the displayed identity, (1) is equivalent to vanishing of $S_0$ on $E'_n$. Its useful form for computations is to exhibit the right side on generators. This bypasses identification of individual higher instanton arrows. It does not imply that the entire first lowering complex was acyclic.

At weight four, $E_4$ is spanned by $C_4,Z$ and $S_0 Z=0$ by the table. The single relation $S_0 C_4=-\rho X^2$ suffices, including when both sides vanish. The rank theorem thus gives the same criterion as the explicit matric construction without a filtered associator, provided the final chiral action is known independently. In general, if the only even-weight generators at $n=2j$ on $E$ were $C_{2j}$ and $S_0 C_{2j}$, the $i=1$ family with nonzero coefficients and $d C_{2j-2}=0$ would suffice there for $j\ge2$. Any additional generators, including odd classes and higher multiplicities, must be tested separately. Proving generation or (1) at all weights remains open.

For the resulting vacuum-independent algebra one also needs the unit and $S$ to survive independently, as they do in the stated selected invariant complex by R/physical.md and the unit convention. Under those hypotheses, if (1) holds at every positive weight, the only relation on the two-dimensional algebra is $S^2=\xi$.
