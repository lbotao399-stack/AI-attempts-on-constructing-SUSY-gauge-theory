# The new scalar in an equation and the old local contact matrix

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

Take the measured local columns of
[Local §§1–2](../overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md),
including all the actual bounded Borel stencils, their spin
weights and their polynomial envelopes. Use [Start](start.md),
$0\le m\le a\rho$, $R=R_j=L^{N-j}$ after $N-j$ integrations.
All the estimates below are before inserting the physical
operators at $t\le s$. We use the level $s$ for the stop.

## 1. A bound with one required mass

Use one or two distinguished local directions with numerical
factor $b$ per site per direction. They will be odd singlets
with $b=a^{3/2}$ or $a^{5/2}$, or gauge singlets with $b=a^4$.
Use $Q\ge1$ for the constants of Local §2, including its
first-step polynomial and fixed powers of all one-step losses.
For fixed local stencils at this fixed plateau $Q\le P_N$.
For the longer gauge averages of that section one can use
$Q=a^{-o(1)}$, allowing the factor in Local (6).
That larger first-step price applies only to the distinguished
long stencils, **never per mass occurrence**.

Let $D_p(j)$ be the per-anchor cost for $p=1,2$ distinguished
labels, summing all mass degrees at the radius in
[Analytic §1](analytic.md). Include a newly extracted scalar
in that cost, then take it out of the iteration. Write
$D_p^+(j)$ for the part with positive mass degree. Up to a
fixed power of $Q$ per displayed bound,
$$
 \begin{aligned}
 D_p(j)&\le Q^C b^p R^{6p/5},&
 D_p^+(j)&\le Q^C \rho a_j b^p R^{6p/5}.                           \tag{1}
 \end{aligned}
$$
For **odd** directions replace $6p/5$ throughout by $3p/5$.

Here is a verification. At the first step use the held-link
proof of Local §2 on the union of the distinguished stencils.
Their number is at most two. No differentiated Borel function
is needed. In the tree slice the density change carries the
inverse Haar Jacobian of just these arguments, cancelled in the
absolute integral after the derivatives as there. Additional
mass factors have no held-link arguments. In the connected
sum an extra mass input costs at most $P_N\rho a$ including
the raw slot costs, choices of roots and hit conversions.
The long-stencil cover, weights, and all derivatives falling
on the long stencils cost the factor of Local (6) on each of
the at most two designated vertices. In the failed case keep
the actual supplying set before restoration as in Local §2.
One can see the bound by the rescaled hit proof of
[Connected §3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md):
give those one or two vertex types their extra inverse
$Q$ powers before the rescaling, and give the mass vertices
their usual inverse scale polynomial. The hit after rescaling
fits the same cover reserves. Undo the costs on the designated
vertices only once each. The sum over the other vertices is
geometric as in [Columns §1](columns.md). An extra required
mass therefore supplies $\rho a$ up to fixed polynomial
losses. This argument also works with a fixed separate first
list of adjoints as specified in §2 below.

Afterwards, a single occurrence with its attached mass powers
has the singlet multipliers of Local (4). The factor from
nonlinear terms with this same set of distinguished labels
on one occurrence is at most $P_N\rho a_{j+1}$ by Analytic (3).
Thus after the linear half allowance the combined multiplier
is at most $3L^{\gamma_p}/4$, where $\gamma_p$ is the exponent
used for $R$ in (1). For $p=2$ the remaining forcing costs
$P_N D_1(j+1)^2$. The positive-mass part permits the same
homogeneous multiplier on $D_p^+$, with forcing bounded by
$$
 P_N\left(\rho a_{j+1}D_p(j+1)
   +\mathbf1_{p=2}\big(D_1^+(j+1)D_1(j+1)
                        +\rho a_{j+1}D_1(j+1)^2\big)\right).
$$
First sum the estimates for $D_1,D_2$, then $D_1^+,D_2^+$.
After division by the indicated weights the multipliers are
at most $3/4$ and $3/(4L)$ respectively. This proves (1).
No $Q$ is iterated as a linear multiplier.

## 2. Centered local rows and corrected equations

For an ordinary measured chiral row $g$ use $b=a^{5/2}$
on its two directions $g,g'$. A single odd direction has
no scalar. The stopped evaluation costs $P_N a^{5-6/5}$
for a double or two singles. The sum of scalar costs on the
two directions is at most
$$
 C_d P_N a^{5-4}\sum_{j=s}^{N-1} R_j^{6/5-4}\le P_N a .
$$
This already suffices without the additional charge gain.
By [Source (5)](source.md) and the scalar division in Analytic,
$$
                    [P_m(g)]_m\le [P_{m,s}(g)]_m\le P_N a .         \tag{2}
$$

For a local equation, take $F_{\rm eq}=a^{-1/2}v^T$,
$v_x=a^2 h_x$, $f=F_{\rm eq} C^{-1}$ and $e=fB^T$.
By Source (6) we must estimate the signed reading of
$\sigma(e\zeta)(e'\zeta)T^m_s$. Use the identity of
[Adjoints (1)](../overlap_adjoint_20261205/overlap_mixed_local_dec25.md)
on $U_m\Psi$. It is the ordered microscopic ket
$$
             \sigma(f'X^\dagger)(fX^\dagger)U_m\Psi ,
$$
with the same substitution. The adjoints are in the reversed
order of the exterior multiplications. They sit **before**
the mass factors. In particular simply treating them and
the $X$'s of a mass as anticommuting would be incorrect.

To implement this at the raw step take the two adjoint
directions on a separate left list as in Adjoints §2, followed
by the raw $X$ list. Each list separately has distinct
coordinates in a nonzero selection. The raw end may be
either a creation or a removal. Use the ordered canonical
contraction with the following lists, including all contractions
between the two raw lists, as in
[the rectangular formula (6)–(7)](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md).
There is at most one target per signed coordinate per
list before relaxing the matching. The fixed extra list
therefore changes the send constants by a bounded factor.
Likewise at a failed site there are at most two additional
adjoints before taking the assigned-set bound. In a
disconnected term the complete marked factors, with their
sources, are even, and any cross contraction is by definition
an edge. Thus the ordered rule gives the same rooted
majorant, with no mass-order loss. One could also move
the two adjoints through $U_m$ by the CAR, keeping the
induced linear $mX$ terms and the scalar from the second
move. Those are precisely the incident contractions just
included.

Take $b=a^{3/2}$ in the odd version of (1). The stopped
two-direction reading costs at most $P_N a^{9/5}$.
Now the sum of the crude scalar costs would contain $a^{-1}$.
A scalar from just one adjoint is impossible by parity,
and a scalar on both at mass degree zero is impossible
by charge two modulo four on all branches, as in Adjoints §1.
Consequently **every** numerical extraction on these directions
uses $D_2^+$. Its summed absolute cost is at most
$$
 C_d P_N \sum_{j=s}^{N-1}
          (a R_j)^{-4} \rho a R_j\,a^3 R_j^{6/5}
       \le P_N\rho\sum_{j=s}^{N-1} R_j^{-9/5}\le P_N\rho .          \tag{3}
$$
This term is allowed to be larger than every fixed positive
power of $a$. Cauchy–Schwarz in Source (6) now gives
$$
     [\|(e\zeta)T^m_s\|]_m
        \le P_N(a^{9/10}+\rho^{1/2}).                              \tag{4}
$$
This estimate will be used after the measured ordinary
arguments have been removed, so it pays only polynomials
and never an inverse power of $\rho$.

## 3. Local means and gauge averages

Use $b=a^4$ for the gauge averages $Y$ of Local (3), including
their stated wider range $h<h_*$ and the site products of the
local columns. Center first at the **massive** vacuum mean
$\mu_m=\mathbb E_m Y$. The proof of Local §5 applies with
(1), using $\nu_m$ for the complete-line reading. Explicitly
the accumulated scalar on one direction differs from $\mu_m$
by at most $C_{s,d}Q^C a^{14/5}$ from the stopped increment.
On two directions the mixed scalar after summing roots costs
$C_d Q^C a^4\sum_{j=s}^{N-1}R_j^{-8/5}$. The remaining mixed
increment, the two single increments and products involving
centered scalar differences cost $C_{s,d}Q^C a^{28/5}$.
All pure mass factors cancel as in Analytic §3. Thus
$$
       \int |Y-\mu_m|^2d\nu_m\le C_{s,d} Q^C(a^4+a^{28/5}).
$$
To compare means the scalar at mass degree zero is exactly
the old one. The additional linear scalar now costs
$$
 C_d Q^C\sum_{j=s}^{N-1} (aR_j)^{-4}
                \rho aR_j\, a^4R_j^{6/5}
      \le C_d Q^C\rho a\sum_{j=s}^{N-1} R_j^{-9/5}.
$$
Together with the two stopped costs this proves, for example,
$$
 \left|\mu_m-\mathbb E_0Y\right|\le C_{s,d}a^{4/5},\qquad
 \int|Y-\mu_m|^2d\nu_m\le C_{s,d}a^{5/2}.                          \tag{5}
$$
Here $Q=a^{-o(1)}$ suffices. In particular there is no use
of a new pressure estimate at a changed mass. Apply the
massless evaluation in
[Table §4](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
to $\mathbb E_0Y$ and use (5). This gives the same local
mixed matrix, all its cross terms and the same bounded
moments of squared column norms on $\nu_m$, by the
polynomial envelopes and Chebyshev as there.
