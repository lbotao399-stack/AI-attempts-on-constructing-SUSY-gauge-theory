# The individual clover and gluino variations at an elementary contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E12.2, E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **670363ab205d93560eb8c30523dc9b05111b2c63**.

Use the fitted massless SU(2) adjoint Majorana half-overlap with positive
exponent, fixed orientation and collar, periodic links, four antiperiodic
spin axes, angle zero, trivial imposed center, all saturation terms and
the original signed division. Keep the same delay, coupling and vacuum
selections, and take the microscopic limit at each selected period
before the local period limit. Assume the cited estimates on their
stated domains, including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7, pp. 954–955, before testing
any shared product.

* [Transport (1)–(8)](overlap_marked_transport_dec29.md)
  **7b07887228391c13993ede273bcf76d724252bdf**.
* [Finite (1)–(3)](full_amputated_susy_contacts_dec07.md)
  **73708757cad3fc2c050edf3ba5194a867465bc37**.
* [Ward §§2–3](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Coefficients (1)–(3)](overlap_local_ward_coefficients_dec28.md)
  **5f5045f046215936ef2077bd1f3862057f91c112**.
* [Edge (1)](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Line (4)–(5)](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Current (1)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Bands (2)](overlap_occupied_bands_dec24.md)
  **f7332454fb005e30cec2a97a8cb97eaced2631b5**.
* [Bonds §§3–4](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §2](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [CPairs §§1–3](overlap_local_ward_curvature_pairs_dec28.md)
  **d822a111342b8fb3abadd5dc4c1e28337bb57624**.
* [Fluctuation (6)](overlap_six_run_fluctuation_dec27.md)
  **f671c1ed56068fb658a51b015a4610d5b145c6d8**.
* [Curvature (9)–(12)](overlap_completed_curvature_dec28.md)
  **7d10592356da699c89551b909406a988027e417d**.
* [Measured (1)–(4)](overlap_gap_ward_measured_dec27.md)
  **c764b5046916274e977075e67ae988b315510e36**.

## 1. A local term that does not cancel

Take the list of Transport (1) with its projection, graph and
fixed-width prescription. Thus an even label $i$ has the site
factor $a^2 R_v^i F_{\rho\sigma}(v)/g$ and an ordinary label $j$
has $a^{5/2}R_w^j\lambda(w)$. Here $a=a_N$ is the spacing,
$R$ transports in the adjoint to the cell corner, $F$ is the
four-leaf clover of Edge (1), $g$ the bare coupling, $\rho<\sigma$ an
increasing plane, and $\lambda$ the original gluino. Use the
variation $Z_NgQ_\xi/(h_Nt_N)$ of Coefficients (2) on **one**
specified position, with current multiplier $Z_N$, slot and
connection weights $h_N,t_N$ and commuting spin profile $\xi$.
Keep the spin row $\xi^T C$ on the left, with charge matrix $C$.
Use field order, with the odd velocity at the far left.

Write $y=x_N$ for the running reference and use the bounded positive
$d_N=g\sqrt a Z_N/(h_Nt_N)$ of Curvature (9). Use the positive
chirality projector $P_+$ on the displayed spin row, and the
reflected formula for the other chirality. The profile of the
variation is smooth with bounded first derivative. First use
bounded deterministic product profiles $f_i,f_j$ in the cells.
For a mixed pair use the discrete integral
$$
  a^4\sum_{\substack{v\\\mathrm{common\ cell\ sites}}}
      f_i(av) f_j(av)\,\xi(av)^T C                                  \tag{1}
$$
on the left of its spin matrix. Include the connector of CPairs §1
with its inverse color metric. In particular there is no additional
color divisor for equal corners. Every remaining pair uses CPairs
(1), in the **same** graph integral with the unmarked retained
coefficient. Sum once over pairings.

If there is exactly one ordinary position $j$, the pair $i,j$
has the following two individual spin matrices. For a variation
on $i$, use only the pairing with its own $j$ and pair the other
even positions. For a variation on $j$, sum over all possible $i$.
Use $k(q)$ and the positive $\omega(q)$ of Bands (2), for momentum
$q$ in the zone $[-\pi,\pi]^4$.
$$
\begin{aligned}
 i:\quad&
 d_N \gamma_\rho\gamma_\sigma P_+ C^{-1}
  \int_{[-\pi,\pi]^4}
      \frac{\sin^2 q_\rho\,\cos^2(q_\sigma/2)
           +\sin^2 q_\sigma\,\cos^2(q_\rho/2)}
           {\omega(q)+k(q)}\,\frac{d^4q}{(2\pi)^4},\\
 j:\quad&
       -2d_N\kappa\,\gamma_\rho\gamma_\sigma P_+ C^{-1}.
                                                                    \tag{2}
\end{aligned}
$$
Here $\kappa$ is the clover variance of CPairs (6).
For every other count of ordinary positions both actions vanish
in the limit. The error in the comparison to these prescriptions
at fixed retained level $t$ and period $d$ is at most
$C_{t,d} y^{-1/60}$ in the projected variation of Transport.
Constants may include the fixed lists, widths and profile bounds.
Use the empty pairing with value one.

For the current on the positive profile derivative the two
multipliers of (2) are $-q_N,-1$ respectively, by Current (1).
The relative link coefficient $q_N$ tends to one. The final common
physical factor and phase are those of Line (5) and Modulus.
In the limits of (1) on fixed continuous profiles integrate
over the common cell. Neither matrix is zero, and their sum in
the original variation is nonzero. This concerns the actual
variation of the **elementary** arguments before incident
subtractions. The completed product with a current on the test
derivative has no further mixed term by Measured (4).

## 2. The surviving positions

By Transport (2) remove the derivative of the indicated $R$ alone.
For the ordinary position the remaining original shift has
coefficient $2 Z_N/(h_Nt_N)$ on $\gamma(F)\xi$. It changes
$a^{5/2}$ times that label to $2d_N$ times the sum of the
six even columns in the Clifford contraction. The two plane
orientations give $\gamma_\rho\gamma_\sigma$. Transposition uses
$\gamma(F)^TC=-C\gamma(F)$, giving the second sign in (2).
For several ordinary positions use the left deletion sign of
Finite (3) on the chosen slot.

For the even position $i$ only the links of its four leaves
remain. The new odd velocity at a leaf end $z$ is within a
bounded distance of $v$. The coefficient on the differentiated
clover, including the factor $1/g$ and the two-endpoint rule
but before the clover divisor, is per endpoint
$$
     a^2\frac{Z_N g}{2h_Nt_N}=\frac{d_N}{2}a^{3/2}.                \tag{3}
$$
The extra single-link matrices and clover factors are bounded.
Each differentiated leaf, after contracting the generator
with its velocity, transforms at $v$ as the original adjoint.
This uses the complete incoming transport at a right endpoint.
The covariance therefore holds for the sum at this position
without differentiating any other transport.

Apply the terminal tests and count of Transport §§2–3 to these
paths. For the clover hit there is no variable bond to sum.
The clover and velocity windows lie at the same terminal up
to bounded offsets, so witnesses there only enlarge the constants
in (5) of Transport. For the shift use the replacement even
column. If $m$ counts ordinary positions before varying, the
cost in powers of $a$ after choosing reciprocal pairs is
$a^{(m-1)/2}$ in either case. A component other than pairs
adds at least two before logarithmic losses. For $m=0$ only
(3) can occur. There is just one odd letter. As in Transport
§3 its centered incidence costs $C_{t,d}y^\varepsilon
M_{t,N}^{-3/2+\varepsilon}$ and an output incidence costs at
most $C_{t,d}a^2$, with $M_{t,N}=a_t/a$ and
$\varepsilon=10^{-9}$. This pays $a^{-1/2}$. For $m\ge2$
the half power alone suffices, since at fixed positions
all other costs are bounded by a polynomial in $1+y$.

It remains to treat $m=1$. The shift is exactly the application
of CPairs (1), (6) just described. For (3) repeat the equal-site
reduction of Transport §4, with a bounded neighborhood of the
terminal protected. At unequal sites the final time run or
the penultimate run in direction $1$ again gives zero after
the one adjoint average. The strip cost is at most $C(1+y)^C a$.
Coincidences of two distinct pair sites cost $C(1+y)^C a^4$
and can be assigned once. The two odd letters now have sites
$z$ near $v$ and $w$, the ordinary site. If their labels belong
to distinct pairs, remove the set $d(v,w)\le a^{-1/2}$ at
cost $C(1+y)^C a^2$ by the two independent site counts. Here
$d(v,w)$ is the fine maximum distance on the torus. On the
complement use Variation (1) on both letters to gain
$C_{t,d} y^{2\varepsilon} a^{3/2-\varepsilon}$.
Fine contraction requires coincidence. An output incidence
has the gain already used above. This leaves just $w=v$
for the two varied and ordinary arguments in their common
pair. Its overall power is $a^{3/2}a^{5/2}=a^4$.

## 3. The local contraction on the original measure

At the common site keep all terms of the **raw** pair, including
the fine half form of Contacts (1). Use the local argument
of Bonds (5)–(7) with the radius $R=\lceil y^{1/32}\rceil$
of Moving §2. This $R$ denotes a box radius, distinct from
the transport matrices. In a good box of radius $5R$ about
$v$, the radial gauge has link errors bounded by
$C R^2\tau(y)$ near the center, where the startup threshold
$\tau(y)\le C y^{-1/2} S_N$ and $S_N=\exp((\log\log y)^2)$.
Make the frame change **after** the link derivatives. Keep
the external $R_v^i,R_v^j$ in the corresponding frames. The
differentiated leaves and incoming endpoint transport may now
be evaluated at identity at cost $C R^2\tau(y)$ per matrix.
The spin profile at the velocity may be taken at $v$ with
error $C a$ on the lifted stencil. A spin seam acts on both
spin sections, with the same resulting local formula.

In this gauge use the undivided relation at the velocity slot
$$
       \lambda_z=(G_R D\lambda)_z+(B_R\lambda)_z,\qquad
       B_R=1-G_R D .
$$
Here $D$ is the massless half-overlap, and $G_R$ is the cutoff
free inverse of Bonds. The equation on the right pairs with
$\lambda_v$ by $-C^{-1}$ in field order at its own site.
The cutoff is one there. This gives
$$
                      -G(z-v) C^{-1}                               \tag{4}
$$
times the identity color pairing and the actual unmarked
coefficient. The other derivative hits the original retained
output if present. Its norm costs at most $C_{t,d}R a^2$ by
the $C R$ row bound and Variation (7). The equation can be
used in a link-dependent gauge, since it differentiates
only the fermion variables. The output may also be expressed
with centered letters. Only their original part is varied.
This explains why replacing the raw propagator by the
centered one in (4) before the calculation would be unjustified.

For $B_R$ ending inside radius $R/8$, the sum of the suprema
of its entries on the good set costs $C(R^3\tau(y)+e^{-c R})$
by Bonds (6), including any possible fine contraction. For
the rest the sum costs $C$, but every endpoint is at distance
at least $R/8$ from $v$. Apply Variation (1) to both surviving
letters, with the cap eventually larger than $R$. Their gain
is $C_{t,d}y^{2\varepsilon}R^{-3+2\varepsilon}$ and there is
no fine contraction. For any output contact use Variation (7).
Consequently, before the other clover factors, the error is
bounded on the good set in integrated norm by
$$
 C_{t,d}y^{2\varepsilon}
 \big(R^3\tau(y)+e^{-cR}+R^{-3+2\varepsilon}+a+R a^2\big).
                                                                    \tag{5}
$$
The external transport matrices have norm one. The estimates act on the full coefficient before multiplying
by that bounded test. In (4) the local frame at $v$ cancels
in the color pairing. No condition on the rotations away
from the successful box has been imposed.


On all remaining clovers require the incident faces unflagged
when using (5). Their product then costs at most $C S_N^b$
for list length $b$. The net cost is at most $C_{t,d}y^{-1/16}$
since $(3-2\varepsilon)/32-2\varepsilon>1/16$ and $S_N$ grows
more slowly than any positive power of $y$. On the excluded
set use the **original** expression and the proposed leading
term separately. Charge just one supplying flag among $C_b R^4$
possible sites, with all clovers bounded by $C\sqrt y$. Variation
(1) gives a factor $e^{-S_N^{3/2}}$ against polynomial costs.
The product of all remaining site weights is summable since
there is $a^4$ per independent pair. Thus (4) holds with the
stated power after summation. This argument uses the integral of
the coefficient norm and keeps the same signed vacuum. It does
not assume a pointwise estimate on an interacting inverse.

The color factor of the mixed pair is now
$R_v^i (R_v^j)^T$ in an orthonormal color frame. The local
contraction has already supplied the identity, so a common
adjoint average sends it to itself. Apply CPairs §1 to the
other pairs and to the remaining relative products. Namely the
common suffix cancels exactly. If the last differing corner
coordinate in the order $2,3,1,4$ differs from $2$, use the
long private segment between the two corner values. The
excluded parallel lines and boundary strips have cost
$C(1+y)^C a$ with the other pair sites fixed. Otherwise the
relative product is exactly the required connector. Restore
the full site ranges after these comparisons. Only the
**other** pairs require replacing a scalar clover average
by its mean. This is CPairs §2 on the unmarked ket with
the mixed connector included among the fixed graph arguments.
Equivalently insert (1) and that connector in the graph
test of the remaining CPairs comparison. The extra integral
has bounded norm. All these steps retain the same graph law
and its original repetitions.

## 4. The four leaves

Take the positive plane $\rho\sigma$. The derivative at identity
of $(U_f-U_f^{-1})/8$ on a link in leaf $f$ is the signed generator
divided by four. With the positive link at $x$ in direction $\mu$
the sum of its two endpoint shifts has multiplier
$1+e^{\mathrm i q_\mu}$ on $e^{\mathrm i q\cdot x}$ in fine units.
The common color action has already been contracted. For the
$\sigma$ links in the four leaves of Ward §2 the oriented sum, including
their divisor, is
$$
 \begin{aligned}
 &\tfrac14(1+e^{-\mathrm i q_\rho})(1+e^{-\mathrm i q_\sigma})
            (e^{\mathrm i q_\rho}-1)(1+e^{\mathrm i q_\sigma})\\
 &\hspace{20mm}=2\mathrm i\sin q_\rho\,\cos^2(q_\sigma/2).
 \end{aligned}                                                     \tag{6}
$$
Indeed the four lower corners have offsets
$0,-e_\rho,-e_\rho-e_\sigma,-e_\sigma$, with $e_\mu$ the
unit step. In each square the two $\sigma$ links are on
the far and near $\rho$ sides, with opposite orientations.
For the $\rho$ links the multiplier is the negative of the
one with the two axes exchanged. No forward link has been
counted twice at an endpoint.

Use (4) with the inverse Fourier multiplier
$1-\mathrm i\slashed{\sin q}/(\omega(q)+k(q))$ of Bonds §3,
where the slash is the Euclidean Clifford contraction.
The constant term integrates to zero in (6). The sine in
(6) selects only the $\gamma_\rho\sin q_\rho$ term of the
slash, by the reflection of each axis. Similarly the other
multiplier selects $\gamma_\sigma\sin q_\sigma$. With the
$d_N/2$ of (3) and the **minus** of (4), the spin numerator
before the last $P_+ C^{-1}$ is therefore
$$
  -d_N\left(
     \gamma_\sigma\gamma_\rho \sin^2 q_\rho\cos^2(q_\sigma/2)
    -\gamma_\rho\gamma_\sigma \sin^2 q_\sigma\cos^2(q_\rho/2)\right).
$$
Anticommutation on distinct axes gives the first line of (2).
The product of two gamma matrices commutes with chirality.
Before the integration the projection can equally be applied
to the left of (6). The two field-order signs in (2) are
opposite.

## 5. Strict comparison

Write $u_\mu=4\sin^2(q_\mu/2)$ for the lattice squared momentum
on axis $\mu$ as in Fluctuation (6), and put the common
factor $\cos^2(q_\rho/2)\cos^2(q_\sigma/2)$ outside the
two rational integrands. Since $\sin^2 q_\mu=u_\mu\cos^2(q_\mu/2)$,
the numerator of the gauge integrand is now $u_\rho+u_\sigma$.
Bands (2) gives
$$
 \begin{aligned}
 k(q)&=-1+\tfrac12\sum_{\substack{\mu\\\mathrm{axes}}}u_\mu,\\
 \omega(q)^2
 &=\left(-1+\tfrac12\sum_{\substack{\mu\\\mathrm{axes}}}u_\mu\right)^2
    +\sum_{\substack{\mu\\\mathrm{axes}}}u_\mu(1-u_\mu/4)
  =1+\tfrac12\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}u_\mu u_\nu .
 \end{aligned}
$$
Thus $\omega(q)\ge1$ and the inequality is strict wherever
two different axial momenta are nonzero. Subtract the integrand of the first line of (2) from that of
$2\kappa$. At each nonzero momentum this gives
$$
 \cos^2(q_\rho/2)\cos^2(q_\sigma/2)\,
 \frac{2(u_\rho+u_\sigma)(\omega(q)-1)}
      {\left(\sum_{\substack{\mu\\\mathrm{axes}}}u_\mu\right)
          (\omega(q)+k(q))}.                                      \tag{7}
$$
This is bounded by two and strictly positive on an open set.
The gauge integrand is itself positive there. Therefore
$$
 0<
 \int_{[-\pi,\pi]^4}
      \frac{\sin^2 q_\rho\,\cos^2(q_\sigma/2)
           +\sin^2 q_\sigma\,\cos^2(q_\rho/2)}
           {\omega(q)+k(q)}\,\frac{d^4q}{(2\pi)^4}
 <2\kappa .                                                        \tag{8}
$$
This sign is sensitive to the Wilson scalar $k(q)$ in the
half-overlap inverse even at zero mass.

For equal cells and equal corners, take only this pair, a constant
graph test, empty output, and a plateau on a nonnegative smooth
product with nonzero integral. The matrix
$\gamma_\rho\gamma_\sigma P_+ C^{-1}$ has rank two. By Modulus (1)–(3)
$d_N$ has a strictly positive successive limit. Consequently the
two **individual** bare variations have nonzero limits, and
their sum has a strictly negative coefficient in the indicated
field order. A shift to a completed measured action with zero
mixed current term must compensate this finite contact. In
particular dropping the two path derivatives by Transport (2)
does not justify dropping the contact. The coefficient of that
compensation is fixed on these tests by (1)–(2), with the
opposite sign. No argument here selects a unique distribution
of a shared counterterm between the two positions.

This calculation does not include a microscopic equation on
an elementary argument, a shrinking width, or the derivative
of a separate factor of a joint Borel observation. No grade
change is claimed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
