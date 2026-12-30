# Marked consequence and a two-sided test of the exponent

This uses the **additional** individual marked-step assumptions
in [charts](charts.md), beyond the unmarked assumptions of
[normalization](normalization.md). Write $D_1=e^{-u_0^A}z_1$,
$r_*=J-s_*$ and $V_*=V_{s_*}$. We work with the original
common fit. Both statements below stop the external transfer
at $s_*$, even for large physical periods.

## 1. Why an exponent one enters

Take the single signed site-pair sum $M_\sigma$ from (1) at
microscopic birth. It costs $P_{\rm raw}=C(1+\beta)^C$ per
anchor after step one, allowing the finite color sum, by the
one-occurrence bound of Marked/step 179–208. It has charge
two modulo four relative to the unmarked ket. A single such
input cannot give a scalar extraction. Read the linear coefficient
of one commuting square-zero label (two slots). Even if the
unscaled cost is large, rescale into the input disk and recover
that coefficient by homogeneity. Only the linear even
estimate $C_e L$ after summing child roots is needed for each
remaining step. The terminal absolute cost for exactly one
active occurrence is $\le C V_* e^{C V_*}$ times its last
anchored cost. This follows by designating it once in the
regular exponential or the disjoint packing, dropping
incompatibilities in the absolute majorant and using the
unmarked factor bounds of charts. Here and below terminal
constants can depend on $L,h_*,x,s_*$ through the scalar
telescope to $u_0^A$. The test here pairs the **original
insertion** with the last plus bra, preserved by the
substitution. It differs from the coarse test (1) on the
unmarked output.

Adding the two chiralities therefore gives, for real data,
$$
          0\le D_1\le C V_* e^{C V_*} P_{\rm raw}
                                   (C_e L)^{r_*-1}.                \tag{21}
$$
The two inputs may be estimated separately. With (18) this
implies at a fixed physical period and the generic common
targets there
$$
  1\le \liminf_{J\to\infty}\frac{\log D_1}{J\log L}
     \le \limsup_{J\to\infty}\frac{\log D_1}{J\log L}
     \le 1+\log_L C_e .                                            \tag{22}
$$
Here $C_e\ge1$ may be enlarged. This is a test of the
scale loss, with a fixed gap $\log_L C_e$ in the exponents.
For example an improved proposed linear bound
$C L^{1-\epsilon}$ with $C<L^\epsilon$, at every remaining step
and with the same birth and terminal bounds, would contradict
(18). The elementary $L$ per step is necessary at exponential
order. One must keep the fitted scalar compensation in this
comparison.

## 2. All orders in the specified dictionary

Use a fixed $k$-element subset of the $n_\sigma$ physical rows of
[README](README.md) and the opposite site-pair labels of W/moments
(W1). Keep the full two letters in each pair. As in Marked/multiscale
§1, use three independent commuting square-zero copies of the
**whole** site pair sum at each site. After multiplication send a
monomial using $j$ copies there to $z_v^j(3-j)!/6$. The binomial
choices then give $1/j!$ and fourth powers vanish by three colors.
This map contracts the absolute coefficient sum at equal radii.
Only now identify the $z_v$. Restore the original odd order with
its sign and discard label collisions. The radius per odd variable
is $\alpha$, per pair copy $\gamma^2$, with
$$
 \alpha=\frac1{aQ(1+k)},\qquad \gamma=\frac aQ,\qquad Q=C(1+\beta)^C .
$$
Until specialization retain all site and label records, including
those of scalar extractions.

Choose $\lambda>1$ such that
$C(\lambda^{-1}+\lambda^{-2})\le1/2$ for the linear estimate
(S3) and $\lambda\le L^{1/10}$. The original choice
$\lambda=L^{1/10}$ suffices at the large-$L$ margin in Marked.
A smaller constant is possible only when it also meets this
test. Let $r$ count steps from the microscopic input, and use
inflation per **degree** (one per odd variable, two per pair)
$$
       R_r=a^{-1}(\sqrt L\,\lambda)^{-r},\qquad
       R_{r_*}\ge n_0 L^{2J/5}.
$$
Take $E=C_0^{-1}(1+x_J)^{-M}$ with fixed $C_0,M$ large enough
for $p_s E\le1/4$ at every step. Here $p_s$ is the polynomial
bound for the nonlinear cost in Marked/step §2. The fine input
per anchor measured with $R_1$ is bounded, excluding raw
stencils and letters, by
$C(2k a^2\alpha R_1+3\gamma^2 R_1^2)\le C'/Q$.
Take the polynomial $Q$ large enough for the entire first-step
series with $P_{\rm raw}$ to be bounded by $E$ independently of
the number of labels and side. This uses $\beta\asymp x_J$.
At later steps odd and even inputs have degree at least one and
two respectively. The radius change in the two terms of (S3)
then gives multiplier at most $1/2$. The nonlinear cost can
retain the old inflation. For an incoming norm $D\le E$ the
new active and fresh scalar costs are therefore each at most
$D/2+p_sD^2\le3D/4$. The bound at step $r$ is
$E_r=E(3/4)^{r-1}$.

The relative charge of $o$ odd occurrences of **one** chirality
$\sigma$ and $f$ opposite pair occurrences is
$\sigma(o-2f)\equiv\sigma(o+2f)\pmod4$. The projection on
unmarked changes in charts preserves this charge. Every nonempty
extracted scalar therefore has degree at least four and divisible
by four. Leave earlier scalars outside the active recursion.
At original radii their total exponent has norm bounded by
$$
 s_0=\sum_{r=1}^{r_*} N^4 L^{-4r} R_r^{-4} E_r
          \le E d^4 \sum_{r\ge1}(\lambda^4/L^2)^r .                 \tag{23}
$$
In particular it is small at each fixed $d$ after delay in depth.

A final pairing with plus now requires degree **two modulo four**
since the unmarked state has rank difference two modulo four.
This follows on the actual histories from A/occupied_determinant
(2) and also in the assembled expansion by the relative charge
projection. Thus $k+q$ must be odd. On the relevant terms of
the product of scalar and active factors the active degree itself
is two modulo four and at least two. No pure scalar term
contributes, even when the regular exponential has many scalars.
The active terminal bound at inflated radii is
$$
       B_*=e^{C V_*}\big(\exp(C V_* E_{r_*})-1\big).
$$
Indeed one can sum both exponentials by absolute factors and
ignore exclusions in the gas, separating terms with at least
one marked increment as in Marked/multiscale (M4). This
includes the original compensation to $u_0^A$. Pairing and
integrating cost at most one in these norms. Spending only two
powers of the **active** inflation and then restoring scalar
factors at original radii gives
$$
 \begin{aligned}
 0\le I_{\sigma,k,q}
 &\le \binom{n_\sigma}k (aQ(1+k))^{2k}(Q/a)^{2q}\,\Xi_J,\\
 \Xi_J&=\frac{e^{s_0} R_{r_*}^{-2} B_*}{D_1} .                     \tag{24}
 \end{aligned}
$$
Here the numerator bound is an absolute coefficient estimate
of the integral. Use $J\ge J_*$ and $D_1>0$ for this
division, with the fixed allowed profile and tile conventions.
W/moments (W2) ensures the indicated signs of
each complete subset before integration. No absolute estimate
under a pointwise $c_1$ tilt has been used.

At the common targets of (18), fixed admissible $\lambda$
and each fixed side,
$$
        \Xi_J\le L^{-J(2-2\log_L\lambda+\log_L(4/3))+o(J)} .        \tag{25}
$$
This uses $B_*=O_{d,L,h_*,x}(E_{r_*})$,
$R_{r_*}^{-2}=O_{L,x}(L^{-J}\lambda^{2J})$ and (18).
In particular $\Xi_J\le1$ eventually, uniformly in the label
counts and stencil choices at that side. With $p=2k$,
$Q'=Q^2$, $1+k\le2k$ for $k>0$, $q!\le q^q$ and $0^0=1$,
this yields the conditional (R8) target
$$
       I_{\sigma,k,q}\le\binom{n_\sigma}k
                     (Q' p a)^p (Q' q/a^2)^q/q! .                 \tag{26}
$$
At $k=q=0$ the left side is **zero**. The unweighted sum
over the two chiralities at $k=0,q=1$ is exactly one by (1).
Thus for the same $Q$ any common multiplier in (24) must be at
least $a^2/(2Q^2)$. In particular a gain $a^{2+\epsilon}$
for that multiplier with polynomial $Q$ is impossible.
The two-sided restriction is on the original dictionary, not
on arbitrary mixed chiralities or balanced mass derivatives.
No assertion is made for a target outside the specified set or
for an unrestricted joint volume and depth limit.
