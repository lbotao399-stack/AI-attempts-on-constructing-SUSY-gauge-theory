# Absolute conversion and trace amplification

## The signed mass test

Use the two [incident bounds](fine_contacts.md) at $m=0$.
Take signed field order throughout. On the simply connected
reference write $\varphi_N=aM_+/\beta$ and use the same
prescription for the minus sign. In the mass units of
[the two scales](cycle.md) their matrix is the product
of $\Lambda_s$ divided by $\beta$. It has a limit with
bounded inverse at both selections. Indeed after a fixed
level $i$ the product divided by $\beta_N/\beta_i$
differs from identity by at most the exponential of
the error in [the tangent estimate](tangent.md) minus
one, uniformly over finer cutoffs. The earlier finite
products converge on the selected limits.

Even at $2h^\vee=4$ the limiting plus mass is killed
by $\bar Q$. To see this, take $i$ along the interior
levels in [the scaled test](line.md). In the scaled
mass coordinates the matrix of these two fields,
apart from a nonzero common scalar, tends to the
identity by the preceding tail bound and [the Wick
calculation](wick.md). In particular its condition
number is bounded. The $\bar Q$ kernel tends to
the free plus line by [the multiplet proof](multiplet.md).
Consequently the angle of the original limiting
plus field to that kernel is zero, by the bounded
inverse after removing the common multiplier.
At higher orders the charge gives the same result.
Thus $Q\varphi$ is nonzero by the mixed derivative
identity. This reasoning applies on every sufficiently
large selected fixed side and in the second limit.

Use the two projections on vector spinors
$$
 U^\flat_\mu=\tfrac14
  \sum_{\substack{\nu\\\mathrm{axes}}}\gamma_\mu\gamma_\nu U_\nu,
 \qquad U^\sharp=U-U^\flat.
$$
Clifford multiplication gives
$S^\flat=0,\ T+S/2=\gamma_\mu G\cdot X/2$
in component $\mu$. Thus with $J_N$ of
[the microscopic calculation](microscopic.md),
$$
 J_N^\sharp=Z(p_1-p_2/2)[S],\qquad
     \gamma\cdot\bar J_N=2Z\overline{p_2}[Y].                     \tag{1}
$$
The limiting second entry is nonzero by the
[stress trace test](trace.md) and (1) of
[the multiplet](multiplet.md). In fact contraction
with the alternating spin form annihilates the
symmetric spin pair and leaves twice the corresponding
coefficient times the nonzero mass descendant.
Its multiplicity is one. The sharp entry is nonzero
by the free current test. The two projections act
on external indices and commute with the current
transport. These are two independent multiplicity
coordinates. In particular the normalized sharp entry
has a bounded direction and the trace entry gives a
nonzero test on $Zp_2[Y]$. The trace of the conserved
current is not separately conserved as a vector spinor,
by the one-dimensionality of the divergence kernel.

Let $f$ be one on a neighborhood of the support of a
spin test $g$ and zero near a separated exterior $W$
of charge $-1$. Use the desired spin entries and an
arbitrary fixed lifted chart. Write
$$
 A_N=\omega(J_N(\partial^c f)\varphi_N(g)W),\qquad
 B_N=\omega((\gamma\cdot\bar J_N)(g)W)
$$
locally in this calculation. Then
$$
 A_N=(2+o(1))\,\frac Z\beta\,\omega([Y](g)W)+o_{D_0}(1).
                                                                    \tag{2}
$$
Indeed use $J_N(\partial^c f)=Z(D_*-\mathcal E_1+q\mathcal E_2)(f)$.
The test selects the entire $-1$ equation part. In the
$\mathcal E_1$ deletion on the mass the two-slot phase
gives the term
$$
 -2u\sum_{\substack{o,x\\\mathrm{sites}}}
 f(ao)g(ax)\,
    P_+G_o\cdot(1-D)_{ox}P_+X_x .
$$
Its identity part gives the displayed factor two
after the minus in the shell. The other part has
zero linear reading at entry since $D(0)=0$.
The initial norm is bounded up to the pre-ratio
constant by [the anchored derivative proof](deletions.md).
On a constant external slot and curl the finite
truncation error is exponentially small in $b_N$.
The effective shift of this weight $7/2$ reading
costs $O(L_N^{-9/10})$ by [the projection](equations.md).
There is no competing lower reading. A direct gauge
derivative of the mass is zero. All remaining gauge
hits cost at most $P^A g_0^2/t=o(1)$ in the same
units, including the double hit and the contraction
through the multiplier. Hits on $W$ cost an exponential
by separation. In the $D_*$ term solve the completed
pair identity for the bare product. The first entry
of (1) of [the endpoint calculation](fine_contacts.md)
makes its subtracted coefficient $o(1)$ in these
units. The completed term has the gain of (6) of
[the projection](microscopic.md) with the bounded
mass input. The other zero-reading errors at $7/2$
cost $C_\eta H_N^\eta M_{s,N}^{-1/2}$ before the
factor $aZ/\beta$. The latter is at most
$C_\eta H_N^{-1/2+\eta}$. Traversal to $W$ absorbs
the corresponding positive powers of $H_s$.
This gives the *additive* error in (2).

Choose a test with nonzero limit of $B_N$. The two
tested outputs span the same single nonzero field,
so $A_N$ has nonzero limit there as well.
By (1)–(2) first divide by $A_N-o_{D_0}(1)$,
giving a finite nonzero limit of $\beta\overline{p_2}$
equal to the limit of $B_N/A_N$. In particular the
normalized field $(Z/\beta)[Y]$ is bounded in
reference coordinates. The argument has used a
relative error before this last conclusion.
For the reflected action on $\varphi_N$, apply the
second mass estimate of [the endpoint proof](fine_contacts.md)
after reflection. The clover deletion has zero
identity term since the two spin projectors are
opposite. At order four this leaves $o(1)$ on
the now bounded reflected field. At larger order
there is no matching reading. In either case the
reflected action tends to zero.

## A second shell on the same mass

Here the needed vector test has charge two
and top four. Sum a raw two-letter insertion
with one possible profile derivative in $a$
units. Require its norm after division by $h^2$
bounded by the pre-ratio constant, and its readings
in those units bounded. In a separated matrix
element after division of the original insertion
by $\beta$, use the free quotient of these readings
with error $o_{D_0}(1)$. A derivative of the
plus mass becomes $-\varphi_N(\partial_\mu g)$
on a smooth profile $g$. Use the reflected rule
on the minus mass if it has the same charge.

To prove the assertion use a negative derivative
on the profile, the sum-by-parts zero and the
equation with ordered letters
$2X_{+\alpha}\cdot(P_-DX_+)_{\dot\alpha}$
on the leading reading. Use its full deletion
row, projecting on the reference by the opposite
spectator charge. Its scalar deletion has zero
pairing already at fixed links. These three
readings are independent by the two derivative
couplings of [the first argument](fine_contacts.md)
and the rank of the mass derivative. For the
other admissible chirality include the reflected
three, independent by the distinct slot tests.
Their effective matrix differs by $o(1)$ from
the free matrix, using both chiralities in one
inversion. Indeed there is no lower vector and
the higher shift costs $L_N^{-9/10}$ at the
given weight. Thus the projected matrices are
uniformly invertible. Use the whole deletion
equation at separation, the exact telescoping
row and the bounded mass fields just proved.
The discarded terms cost $O_{D_0}(H_N^{-1/20})$
after using the slack for $h^2/\beta$ and
traversing the gap. The same proof by division
by the test norm bounds terms tending to zero
in that norm.

Use now $W$ of charge $-2$ and put
$D'_N=-t^\rho_{\alpha\dot\alpha}
\omega(\varphi_N(\partial_\rho g) W)$ in the
Euclidean axis contraction of [the line](line.md).
For these spin entries
$$
 \frac Z\beta\,\omega(\bar J_N(\partial^c f)[Y](g)W)
 =\frac{a g_0^2 Z^2}{h^2t^2}
                    (2\bar q\, D'_N+o_{D_0}(1))+o_{D_0}(1).        \tag{3}
$$
Indeed use the reflected (6) of the microscopic
calculation. On deleting $Y$ in the spin equation,
only scalar link factors multiply $W$. Its charge
is nonzero at every link on the reference. This
also handles the gauge deletion across the
multiplier. A double deletion has to reach $W$.
After removing $a g_0^2 Z^2\bar q/(h^2t^2\beta)$
there remain the two gauge terms
$$
        -X_i\dot Y_\alpha/2+
                    X_i(\dot D X)_j\partial_jY_\alpha/2
$$
in the deletion matrix basis with the indicated
$\gamma_\nu$ on the direction multiplier $i$.
The second has a clover and hence zero flat
two-spin reading. The fine root is on the
plateau up to exponentially summable tails across
the fixed margin. For the first term the two
endpoints give twice the curl on an affine test.
The four orientations and skew projection give
$4\cdot2/8=1$. The color projection is the
identity on a varied Lie generator. Constant
velocity gives zero circulation. Thus
$$
 -(\gamma^{\mu\nu})_{\alpha j}
       (\gamma_\nu\partial_\mu X_+)_{\dot\alpha}\cdot X_{+j}
 =2t^\mu_{\alpha\dot\alpha}\partial_\mu\mathsf M_+
       +(\gamma\cdot\partial X_+)_{\dot\alpha}\cdot X_{+\alpha}.
$$
The equality contracts the orthonormal spin and
axis frames. For letters in slots $i,j$, the tensor
on the right is
$2t^\mu_{\alpha\dot\alpha}C_{ij}
+\delta_{\alpha j}(\gamma_\mu)_{\dot\alpha i}$,
by the Clifford matrices, also [checked directly](../checks/fine.py).
The last equation has zero separated limit in
the vector test. No minus mass is added in this
leading tensor. The incident counterterm of the
remaining pair costs $o(1)$ in the parentheses of
(3), by the last entry of (1) of [the endpoint proof](fine_contacts.md)
times $t^2/g_0^2$ and the vector estimate. The
completed pair costs $o_{D_0}(1)$ additively,
since $(Z/\beta)[Y]$ is bounded.

Finally choose disjoint nested derivative shells
of $f_2,f,f_1$ about the same mass, from inside
to outside, and test
$$
 (\bar J_N(\partial^c f_1)-\bar J_N(\partial^c f_2))
                     J_N(\partial^c f)\varphi_N(g) W.
$$
The inner term tends to zero by the reflected
action just proved. In the outer term apply
(2) with the outer current among the spectators.
The two odd crossings cancel on replacing the
inner pair. Its relative error is now additive.
The left side tends to $c\lim D'_N$ by the
[nested local bracket](line.md). Take the
nonzero derivative test, then apply (3) and
$\bar q\to1$. Consequently
$$
 \lim\frac{4a g_0^2 Z^2}{h^2t^2}=c,\qquad
 \lim\frac{\sqrt a Z}{ht\sqrt\beta}=\sqrt{\frac{c}{8l}},
 \qquad \lim\sqrt{\frac2c}\frac{\sqrt a Z}{ht\sqrt\beta}
                  =\frac1{2\sqrt l}.                              \tag{4}
$$
Use the corresponding fixed-side bracket first,
then its infinite-side limit, with the final physical
factor applied to the whole line at both stages.
For the defining octet calculation the last value
is $1/\sqrt{12}$. Equations (1)–(4) give the
[two-shell calibration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/bareflux.md)
without assuming that axial charge separates the
two masses.
