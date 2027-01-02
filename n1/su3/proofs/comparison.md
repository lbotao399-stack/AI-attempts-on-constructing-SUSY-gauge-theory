# Matching the positive integral to the fitted octet vacuum

OpenAI Codex, 2027-01-01. We use [the extra pair](../../research/overlap_adjoint_20261205/overlap_gram_pair_dec25.md),
[the simultaneous step](../../research/overlap_adjoint_20261205/overlap_gram_step_dec25.md),
[the comparison recursion](../../research/overlap_adjoint_20261205/overlap_gram_trajectory_dec25.md)
and [the vacuum division](../../research/overlap_adjoint_20261205/overlap_gram_division_dec25.md).
Keep all choices of [trajectory](trajectory.md), with the fixed
constants and thresholds below imposed before choosing the target.
Tildes distinguish [paired (1)](paired.md) with its own parameters.

## 1. Removing a two-leg reading from the residual

In the comparison only, allow all even charges. Take at identity
the per-site short constant pair reading of columns §1 on both
signed equal-type coordinates. With the letter factor $h^2$ call
the common value $P_{\rm sc} E$. The two agree by reflection
and quaternionic reality on real data as in charged §1. Use
the complexification of these linear symmetry constraints.
Let $U$ be the translated formal sum of the corresponding
same-type unit stencils with $h^{-2}$ and their good tests.
The unique octet pairing gives
$P_{\rm sc}U=1$, $\|U\|_A\le C_A$, $|P_{\rm sc} E|\le C\|E\|_A$.
The test averages the first site, canceling translation volume.
No scalar gauge or opposite-type wave reading of $U$ occurs.

For the residual $E-(P_{\rm sc}E)U$ the whole projected short
constant on each equal-type pair vanishes. Its lifted symbol
$A(p)=Q(p)k(p)Q(-p)^T$ uses $Q=1-P_M$ for particles and
$Q(p)=\overline{P_M(-p)}$ for holes. Differentiate the same
projection identity with $A$ in place of $k$. The derivative
is in the two bands at zero since $A(0)=0$. Full four-axis
inversion has lift $\pm\Gamma$, acting by the same sign on
both slots. Thus it fixes that tensor and reverses the momentum
derivative, which must vanish.

Consequently inherited (2) holds on the extended residual with
the two previous short zeros as well. Indeed in bilinear order
the flat transmission of the two equal-type slots is
$\sum_{u,z} F(u,0)^T A_z F(u+z,Y)$, for Fourier coefficients
$A_z$ and dual end $F=\bar E_p$ or $E_h$ of occupied §3.
Use both vanishing moments to replace the translation on the
last end by $T_z-1-\sum z_\mu\nabla_\mu$. The two square
bounds after moving one difference to the first end each
cost $C L^{-1/2}$ for $|z|_1\le L$. Above $L$ bound separately
by $C[L(1+|z|_1/L)^2+L+|z|_1]$. In both cases the cost is
$C|z|_1^2/L$ before using the old second moment as in inherited
§3. Transpose and conjugation preserve these bounds. Transport
the two colours to the common anchor and undo by averaging
the path and its transpose with alternating exchange. All
derivative and mask errors of inherited §§2–3 use the real
orthogonal metric on the octet. Same-type slots have no internal
contraction. The other degrees used only even parity and the
absolute slot bounds. This argument does not discard any power
of the charged heat perturbation.

For a separate coefficient $vU$, or $vB/h^2$ on the left at
the very first step, its linear image has norm $\le C_A L |v|$
and reading $Lv+O(C_A|v|)$. Sum columns (1) on the $L^4$
children. Each projected alternating pair contributes $L^{-3}$
and has error $C_A L^{-4}$, including on the raw list. There
is no extra spin determinant or colour multiplicity in this
coordinate.

## 2. One step

Set $W_j=w(y_j)+2^{-(N-j)} y_N^{-1}S_{y_N}^K$. Here $K$ is
fixed after the rough initial estimate. After delay the adjacent
ratios are in $[1/2,2]$, and $W_j\le2 y_j^{-1} S_{y_j}^K$
since the latter profile decreases. Use the following input
disks at $j=s+1$,
\[
 |\beta_j-c_j|\le2r_j,\quad
 \max(\|E_j\|,\|K_j\|_{\rm hit})\le2W_j,\qquad
                 |v_j|\le2L^{-3/2}W_j .
\]
For $j<N$ take the residual with all short zeros and add $v_jU$.
At $N$ replace the arrays by paired (3), with $v_N$ on the
left as above. Use the original kinetic adjustments, setting
$v'_s=P_{\rm sc} E'_s$ after obtaining the regular output $E'_s$.
Before the next step one has
\[
\begin{aligned}
 \|E'_s\|+\|E'_s-v'_s U\|+h^2|z_s|+\tau(y_s)^2|\Delta_s|
      &\le C(W_s/L+L|v_{s+1}|),\\
 |v'_s-Lv_{s+1}|&\le C(W_s/L+|v_{s+1}|),\\
 \|K'_s\|_{\rm hit}&\le C_{L,h}\exp(-c_L S_{y_{s+1}}^2).           \tag{1}
\end{aligned}
\]
The leading $C$ precedes $L,h$. We detail why the larger
disks and lost charge condition are permitted.

With $y=y_{s+1}$, $g=y^{-1/2}$ and $p$ a scale polynomial
as in components, every inherited input after conversion to
hit is $\le p g$ after delay. In the two tree expansions enlarge
a chosen inherited family of size $\eta$ by $\epsilon_*/\eta$
and the remaining small factors by $\epsilon_*/g$ with the
inverse polynomial threshold of components §5. The additional
raw pair has the third signed list, while a formal $vU$ is
in the actual exterior list. Use the original factorials and
check recipient uniqueness on each joint product. Undoing
two multipliers gives $p g\eta$ for nonprincipal terms, using
$\eta^2\le g\eta$ for repetition or the compulsory exponential
when a packing or seed is present. No bound of this type is
needed for a lone residual. Generated terms have the identical
two cumulants of cumulants (1). Once past entry, §1 bounds
the principal residual by $C_A W_s/L$. On entry instead use
the rough $p y^{-1}S_y^{K_0}$ from paired (3). This polynomial
comes from one occurrence before choosing $K$. Choose $K$
larger than $K_0$ plus its degree plus two. This rough cost
is then below $W_s/L$ at $s=N-1$ after delay. For $v$ use
the linear transmission of §1. This proves the first two
bounds before the wave and kinetic changes.

Write $\alpha_s=W_s/L+L|v_{s+1}|$. Kinetic (3) still holds
since all incoming hits are within $pg$. Use the wave trial
disk $32 C_w C_A\alpha_s/h^2$ or its common upper bound on
the input disks, below $g/2$. The fixed equation then gives
$h^2|z_s|\le C\alpha_s$. Only opposite-type slots occur in
the extracted wave stencil and the short slope redistribution.
The remaining wave contribution to the mass test is
$\le pg |z_s|\le W_s/L$. Both scalar adjustments together
cost $\le C\alpha_s/\tau(y_s)^2$ in coupling units but
$\le C_A\alpha_s$ in regular norm. At a failed predicate,
keeping the actual clipped price, the hit is bounded by
$C_{L,h}(1+b)^C\alpha_s/\tau(y_s)$ by kinetic §§3–4.
This beats every fixed inverse power of $1+b$ after delay
even on the enlarged disks. Thus the flag attachments retain
their exponential gain. The final splitting on identical
predicates costs a fixed multiplier by §1. This proves (1),
including holomorphy on interior complex lines with fixed labels.

## 3. Matching by simultaneous equations

Put $v_0=0$. For each trial vector, use each step **once**
on the trial inputs. Return
\[
 E_s^{\rm new}=E'_s-v'_s U,\quad K_s^{\rm new}=K'_s,\quad
 v_{s+1}^{\rm new}=\{v_s-(v'_s-Lv_{s+1})\}/L,\quad
 \beta_j^{\rm new}=c_j+\delta+\sum_{s<j}\Delta_s .                   \tag{2}
\]
Use the maximum norm with denominators
$W_s,W_s,L^{-3/2}W_j,r_j$ on $E_s,K_s,v_j,\beta_j-c_j$,
respectively. The first three outputs on the ball of radius
two have norms at most
$C(L^{-1}+4L^{-1/2})+o_{L,h}(1)$ for the arrays and
$4/L+C(2/\sqrt L+2/L)$ for the mass. Make each below $1/64$.
The mass estimate needs the cancellation of $L v_{s+1}$
**before** the bound. For
$d_s=C_{L,h} W_s/\tau(y_s)^2$ bounding $|\Delta_s|$, one has
\[
 d_s\le C_{L,h}(S_{y_s}^{-1}+2^{-(N-s)} S_{y_N}^{K}),\qquad
            \sup_j r_j^{-1}\sum_{s<j}d_s\le1/64 .
\]
Indeed pay the first terms by $(r_{s+1}-r_s)/256$ after delay
as in trajectory §2. The second sum costs at most
$C_{L,h}2^{-(N-j)} S_{y_N}^K\le C_{L,h} S_{y_j}^K$
since adjacent ratios of the powers of $S$ are below $\sqrt2$.
Its ratio to $r_j$ tends uniformly to zero after delay.

The shift itself costs $\le1/8$. On the unit ball (2)
therefore maps inside the ball, with Lipschitz constant
$1/64$ by Cauchy on unit-direction disks of radius one
within the doubled domain. Use the local input norm for each
step in this argument. Take common lists including zero
coefficients on unused labels. They can be built one level
at a time from the union at entry since output supports
depend on the incoming lists, not on the values of the
coefficients. Iteration converges in weighted absolute sums
including every regular derivative through six. Integration
along chart segments identifies the limiting derivatives.
All linear symmetry and short conditions persist, and the
integrals are continuous by the uniform majorants. Thus the
fixed point is unique, real for real displacement, with
$\beta_{\rm c}=\widetilde\beta_N-6\kappa>0$ and real
$m_{\rm c}=\widetilde v_N/h^2$. At this point $v'_s=v_s$
so the full output, including its charged scalar pair, is
exactly the next input.

The original physical history solves (2) with its own original
startup and $v_j=0$ by the modulo-six selection rule. Retain
the same placements on the neutral sector. Thus only the first
step has a different map. If $e_j$ is the largest normalized
difference at level $j$, then $e_j\le2$. Write
$D=\max_j 2^{N-j} e_j$. For $s<N-1$ the two array differences
at $s$ cost $\le e_{s+1}/64$, the mass at $s+1$ costs
$\le\max(e_s,e_{s+1})/64$. At $j<N$ the coupling difference
costs at most $r_j^{-1}\sum_{s<j} d_s e_{s+1}$. The exponential
weight loses at most two for a neighbour and $2^{s+1-j}\le1$
in the sum. The two top levels cost at most four. Therefore
$D\le\max(4,D/32)$, and by the same derivative bound on the
wave or its individual bounds on the last fine step,
\[
       e_j\le4\cdot2^{-(N-j)},\qquad
       h^2|\widetilde z_s-z_s|\le C W_s\,2^{-(N-s)} .              \tag{3}
\]

## 4. Separate division and mixed readings

At observing level $j<N$ put $f_j=e^{-u_j}\mathcal H_j$ and
$d_j=e^{-u_j}\mathcal Z$, and separately
$\widetilde f_j=e^{-\widetilde u_j}\widetilde{\mathcal H}_j$,
$\widetilde d_j=e^{-\widetilde u_j}\widetilde N(1)$.
Each $d$ equals its corresponding integrated plus pairing.
The stationary data on the observing lattice are identical.
With $A_j=(1+y_j+w_0)V_j$,
\[
 \max(\|f_j\|_\infty,\|\widetilde f_j\|_\infty)\le e^{C(1+y_j)V_j},
 \qquad
 \|f_j-\widetilde f_j\|_\infty
                     \le 2^{-(N-j)} e^{C(1+y_j)V_j}.
\]
Use vacuum (1) and telescope one term at a time. A changed
regular or disjoint packing entry costs $C V_j W_j e_j$
in the exponential majorant, and the change of clipped gauge
price costs $C V_j r_j e_j$. No estimate on the difference
of the two removed extensive scalars is required. By vacuum
(5), if $2^{-(N-j)}e^{C' A_j}\le1/2$ with a sufficiently
large $C'$, then $|\widetilde d_j-d_j|\le d_j/2$. This proves
$\widetilde N(1)>0$ and
\[
 \left\|\mathcal H_j/\mathcal Z-
       \widetilde{\mathcal H}_j/\widetilde N(1)\right\|_\infty
        \le 2^{-(N-j)}e^{C'' A_j} .                                 \tag{4}
\]
For example the difference of normalized densities costs at
most $2\|f_j-\widetilde f_j\|_\infty
(1+\|f_j\|_\infty/d_j)/d_j$. Each separately costs $e^{C'' A_j}$.
Only integrated vacuum normalization is used.

On the remaining history at fixed input links all tags use
the same rules. Differentiating the normalized noise for a
bond gives the centered price times minus the stiffness
$\alpha$. The price is in $[0,2]$, so the transition to level
$l$ has variation at most
$8\alpha V_l|\widetilde\beta_{l+1}-\beta_{l+1}|$ with the
same held input. Telescope the kernels using their real unit
masses. The sum costs $C V_j r_j 2^{-(N-j)}$ by (3).
On a common draw the only column difference is the wave
factor. Each column has norm $\le\rho<1$ since the absolute
row sum of scalar weights is $L^{3/2}$ and its column sum
is $L^{-5/2}$ by uniform distribution of offsets modulo $L$
under box convolution. The spin and colour transports have
norm one. Include the common small wave allowance in $\rho$.
Thus for the cumulative substitution $B_{l,j}$ to level $l$,
\[
       \|B_{l,j}-\widetilde B_{l,j}\|
          \le C\rho^{j-l}\sum_{l\le s<j}|z_s-\widetilde z_s|
          \le C'\rho^{j-l}2^{-(N-j)}.
\]
For a bounded Borel multiplier on the joint retained history
and centered rows at any of those levels, the alternating
evaluation costs the product of row norms by Gram's inequality.
Allow each row to be a sum across levels with square-summed
input costs by Cauchy–Schwarz on $\rho^{j-l}$. Telescoping the
rows, probability kernels and (4) gives difference bounded by
\[
              C_k\,2^{-(N-j)} e^{C A_j}                            \tag{5}
\]
at fixed degree $k$ and unit input costs. Keep all shared
draws. At $j=t$ one can also use the physical observation
of matching §1 in both integrals with **the same original**
matrices, pair and scalar subtractions. Its operator bound
$e^{C V_t}$ is absorbed by increasing $C$ in (5). For example
$t=\lfloor(\log_L\log y_N)/8\rfloor$ tends to infinity with
$V_t\le V_0(\log y_N)^{1/2}$. Then $A_t=o(N)$ at each fixed
period. This yields a vanishing error even with that full
observation. It does not assert variation against arbitrary
functions of the integrated fine links.
