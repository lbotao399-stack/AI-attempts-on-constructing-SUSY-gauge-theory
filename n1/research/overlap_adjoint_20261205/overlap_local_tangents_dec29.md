# One variation on the full list of sixteen local columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [6358d958ed7fe00b5da360548487d2c9ba5e6bc5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6358d958ed7fe00b5da360548487d2c9ba5e6bc5).

Keep [Frames §§1–4](overlap_frame_contacts_dec29.md) throughout,
including the massless SU(2) adjoint Majorana half-overlap, positive
exponent, periodic gauge links, four antiperiodic spin axes, fixed
orientation and smooth collar, zero angle, trivial imposed center,
all saturations and one original signed division. Use the same
selected trajectory and its hypotheses, including
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
In particular keep the whole word on the shared draws of
Proposition 118.6 and Lemma 118.7 on pp. 954–955.

## 1. The local action

Take the fixed period $d$, sufficiently late fixed level $t$, spacing
$a=a_N$, parameter $y=x_N$ and ratio $M=a_0/a$. Keep every label
and budget in Frames §1, including the ordinary and corrected equation
trees down to side one. Keep the averages, the full exterior output,
the history at and below $t$, and joint Borel tests on these data and
the measured graph $W$ or $W_0$. All these readings are spectators
under the variation. Add any fixed number of local rows of either
chirality. For the adjoint column $h_{i,v}$ of
[Table §1](overlap_joint_schedule_table_dec26.md) at site $v$,
with the original choice at rank loss, these are
$$
 \begin{aligned}
 Y_i &=a^{5/2}\sum_{\substack{v\\\mathrm{fine\ sites}}}
                 f_i(av)h_{i,v}^T\lambda(v),\\
 E_i &=a^{3/2}\sum_{\substack{v\\\mathrm{fine\ sites}}}
                  f_i(av)h_{i,v}^T(D\lambda)(v).
 \end{aligned}                                                     \tag{1}
$$
Here $f_i$ is a bounded smooth spin row on its lift,
$\lambda$ the fine gluino and $D$ the massless overlap. Use the
spin transitions of Table. There is no birth on (1). All equation
rows enter one corrected square. The stack $F$ before $D$ in
[Shift (1)](overlap_marked_shift_dec29.md) includes the second
row of (1) with precisely its coefficient.

Use the derivatives and the two removals of Shift (3)–(6) also
for these rows. For the derivative of $h_{i,v}$ use
[Differential (1)](overlap_local_differential_dec29.md).
The weak product rule holds at fixed cutoff. Indeed cut each
rank denominator off as there, differentiate the finite products,
and pass to the limit by bounded convergence in undifferentiated
factors and $L^1$ convergence of the one derivative against
product Haar. The remaining finite measure before normalization
uses bounded smooth kernels on the admitted support and undivided
polynomials. For a Borel spectator first form the marked expression
with no derivative on the spectator. Shift uses integration by
parts only in the fine Grassmann variables.

There is one further subtraction on a **marked local ordinary**
row $Y_j$. For each of its two retained operations take its number
on that row alone, at empty output with no observations and with
the whole original vacuum integration. Subtract the number times
the exact unvaried coefficient on deleting $j$, on the same
observed space as before. Include the sign moving $j$ across
the preceding odd fields in field order. Indeed this is the
derivation sign on replacing the odd row by an even occurrence.
At the cutoff this subtraction is made site by site by linearity.
No number on an observed or partially saturated ensemble is used.

Explicitly, write $\langle\ \rangle$ for the full signed vacuum
reading and use the velocities $b,v(\lambda)$ of Shift §2.
In the next formula use $u$ for the site and $v_e(\lambda)$
for the velocity on a specified derivative $X_e$, including its
endpoint, generator and spin factors. The two numbers are
$$
 \begin{aligned}
 \langle Q_f Y_j\rangle
   &=a^{5/2}\sum_{\substack{u\\\mathrm{fine\ sites}}}
       f_j(au)\langle h_{j,u}^T b(u)\rangle\\
   &=2d_N a^2
     \sum_{\substack{u,\rho<\sigma\\\mathrm{sites,\ planes}}}
      f_j(au)\gamma_\rho\gamma_\sigma\epsilon(au)
       \left\langle h_{j,u}^T F_{\rho\sigma}(u)/g\right\rangle,\\
 \langle Q_g Y_j\rangle
   &=a^{5/2}\sum_{\substack{u,e\\\mathrm{sites,\ link\ derivatives}}}
     f_j(au)
       \left\langle v_e(\lambda)(X_e h_{j,u})^T\lambda(u)\right\rangle .
 \end{aligned}                                                     \tag{2}
$$
Here $g$ is the bare coupling, $F_{\rho\sigma}$ the unscaled
clover, $\epsilon$ the original projected commuting test, and
$d_N=g\sqrt a Z_N/(h_Nt_N)$ with current, slot and connection
weights of [Clover §2](overlap_marked_clover_dec29.md).
Use the reflected spin matrices on the other charge. The
last product includes its original fine half form in this order.
In particular this number has the velocity first. Both numbers
are local in the test arguments. In the last sum only bonds of
the stencil and their actual two endpoints occur. They are
bounded by $C_\delta M^{2+\delta}$ for every $\delta>0$
by [Singleton §§1,3](overlap_local_singleton_dec29.md).

The order of the first number can matter. By Table §4, with $p$
the reading $F_{\rho\sigma}/g$ in
[Moments §2](overlap_spectrum_moments_dec25.md), its Gaussian
joint mean $G_{jp}$ gives
$$
 a^2\langle Q_f Y_j\rangle
   =2d_N a^4
     \sum_{\substack{u,\rho<\sigma\\\mathrm{sites,\ planes}}}
       f_j(au)\gamma_\rho\gamma_\sigma\epsilon(au)\,G_{jp}
       +O_d(y^{-1/60}).                                            \tag{3}
$$
For $h_{j,u}=F_{\rho\sigma}(u)/g$ only that plane contributes,
with $G_{jp}=3\kappa$ for the clover variance $\kappa$.
Choose $f_j,\epsilon$ on a common box with nonzero integral of
the displayed spin pairing. Since $d_N$ stays bounded above and
away from zero and $\kappa>0$, the absolute value of the
unscaled number then exceeds $c a^{-2}$ eventually for some
$c>0$. Equation (3) cannot replace (2) in the subtraction.

The prescription sets the isolated marked vacuum to zero on
each operation. Among scalar multiples of the unvaried deletion
this condition determines the number exactly, since the empty
vacuum equals one. If imposed only in the limit it determines
it up to a scalar tending to zero. No assertion of uniqueness
among other mixing operations is made. To reverse the prescription
add back (2) times the **finite** deletion with its sign, then
the removed terms of Shift (3), (5)–(6), using the incident
difference (4) there once. For the clover mixing of Frames §4
first remove its known equation multiple. No inverse of a
Pfaffian on a sector occurs.

## 2. Result

In field order extend both measured pairing rules of Frames §1
by pairing all the local labels among themselves. The only
allowed local pair is equation first with ordinary, with entry
$$
 -a^4\sum_{\substack{u\\\mathrm{common\ fine\ sites}}}
       f_i(au)C^{-1}f_j(au)^T G_{ij},                              \tag{4}
$$
using the charge matrix $C$ and original spin lifts. Take the
permutation sign of all odd slots together. An impossible pairing
gives zero. Thus only a transported ordinary and a transported
clover can take part in the active pair. Keep the same measured
Haar law and the unmarked retained measure $\nu$ of Frames.

With this rule all three comparisons of Frames (1), the separate
transporter bound there and the compensated identity Frames (2)
hold on the enlarged list. For a mark on (1) alone the retained
action after §1 has norm at most $C_{t,d} a^{1/10}$, for each
of the two operations. This is an estimate in full coefficient
variation before an invariant projection. The other errors stay
$C_{t,d}y^{-1/60}$ and $C_{t,d}y^{-2/5}$ respectively.

Indeed [the site estimates](overlap_local_action_dec29.md)
give error at most $C_{t,d}a^{1/10}$ in reducing to the old
unvaried or individually varied coefficient times the local
pairings, with their **actual unmarked means** in place of
$G_{ij}$. These are the field version of the source polynomial
$e^B$ of [Pairs §1](overlap_local_pairs_dec28.md), with all
shuffles included. They are uniformly bounded, by Table §4.
Apply Frames (1) to the remaining coefficient. Replacing the
means by $G_{ij}$ costs $C_{t,d}y^{-1/60}$ by that same section
and the bounded variation of the measured factors in Frames.
For the separate transporter estimate one needs only boundedness
of the actual means.

The added clover equation of Frames §4 uses the same enlarged
stack. Its mixed field entry retains its minus sign. With the
integral $G$ and fitted relative coefficient $q_N$ of Frames,
the compensation remains $d_N(G-2\kappa/q_N)$ on that equation.
Applying the positive derivative multipliers $-q_N,-1$ gives
$2d_N\kappa$ times the difference of the two mark indicators
in Frames (2), with (4) passive throughout. This includes a
mark meeting the shared square on a local equation.

Apply the retained physical polynomials of Frames §4 in its
original order. For their fixed list $I$ and observed level
$s<t$ the resulting error with the microscopic physical marginal
is still
$$
 C_{t,d,I} y^{-1/60}+C_{s,d,I}M_{s,t-1}^{-1/20},
                       \qquad M_{s,t-1}=a_s/a_{t-1}.                \tag{5}
$$
Indeed the additional measured entries (4) have bounded absolute
values for every fixed period. On the fixed local boxes their
quadratures converge to the stated spin integrals at fixed
period and are bounded uniformly in all sufficiently large
periods. This gives the same fixed-graph and local box passages
in the order of Frames §4. This argument does not exchange a
new microscopic physical mark with an elementary mark.

The remaining tasks include the fermion rays and a common weak
action on conditional measurements with changes of physical
representatives. No E12.2 or grade change is claimed.
[Finite checks](check_overlap_local_tangents_dec29.py) address
only the identities and counts specified there.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
