# Joint scalar mass and gauge step response at the original Wilson contact

The physical trace and all external current marks remain those of the
original signed Wilson–Majorana \(m,\beta,N\). This tests a proposed
local coupling relabeling; it does not vary the original global
normalization \(Z_N\).

Let \(A_m=v F_m^{\rm can}\) be the original gauge-invariant positive
spatial and full-occupation multiplier, \(S_m=A_m^{1/2}\), and
\(T=S_m K_\beta S_m\). On this one original step put
\(T_z=S_m K_{q,e} K_{\ne e} S_m\), the unnormalized local gauge response
(\(q-1\) instead of \(q\) changes \(T_z\) by \(-T\)).
Let \(T_m=\partial_m(S_m K_\beta S_m)\), differentiating the complete
canonical mass factor on the two slots on its sides, leaving all other
steps and every clover pin fixed. This is the symmetric local
mass-source probe. For a joined two-electric contact
\(T_{w^2}=S_m K_{w^2,e}K_{\ne e} S_m\), no real first-order relabeling
of both scalar parameters can remove its relative high-charge part:
\[
   T_{w^2}-aT_z-bT_m-cT
\quad\hbox{has no lower finite form bound relative to \(T\)}
\]
for any finite constants \(a,b,c\) at each fixed \(m,\beta,N\).
In particular the contact cannot be an exact linear combination of
these insertion operators, even before taking a running limit.

Use Gauss-invariant loop vector \(v_\ell\), a normalized plaquette
character with one active link \(e\) and tensor Fock vacuum as in the
contact-spectrum calculation. \(K_\beta v_\ell=\kappa_\ell v_\ell\),
\(\kappa_\ell>0\), with all spectator factors retained, and put
\(f_\ell=S_m^{-1}v_\ell\).
The full canonical finite spatial Fock factor is smooth in \(m\) in
the signed mass window, uniformly invertible in each spatial fiber
at fixed lattice, and norm differentiable as a multiplication
operator. The derivative of its positive square root is bounded
at each fixed lattice (e.g. use the Sylvester equation
\(S_m \dot S_m+\dot S_m S_m=\dot A_m\) and its convergent exponential
integral). This does not assert a volume-independent bound.
Then
\[
 \frac{\langle f_\ell,T_m f_\ell\rangle}{\langle f_\ell,Tf_\ell\rangle}
 =2\operatorname{Re}\langle v_\ell,\dot S_m S_m^{-1}v_\ell\rangle ,
\]
because the kinetic eigenvalue can be moved to the unmarked side in
each ordered derivative term. Its magnitude is bounded independently
of \(\ell\). By the exact Bessel ratios, \(T_z/T\) on the same vector is
\(\ell/\beta+r_\ell\), and \(T_{w^2}/T\) is
\(-\ell(\ell-1)/\beta^2+3r_\ell/\beta\). Since \(0<r_\ell<1\),
the joint mass/gauge/normalization shift cannot cancel this opposite
quadratic growth. For a relative bound one would need frequencies of
the **evolved** original current or cancellation against additional
ordered non-scalar insertions. A fictitious change to the global
coupling and partition is not part of this response.

The same quotient computation works for a local mixed gauge/mass
first derivative \(T_{zm}\); on \(f_\ell\) it equals the displayed mass
quotient times \(\ell/\beta+r_\ell\), hence grows at most linearly.
The same proof does not cover an independently supplied second mass
derivative or all possible local counterterm shapes; one would have
to keep its kinetic factors between both differentiated operators.
A pure second gauge derivative at that kinetic slot is precisely the
response needed for the joined scalar contact, not a first-order
relabeling of it.

## What a true ordered current calculation can use

For the original half-history \(B\) of the previous response use
\(G_{zm}=\operatorname{Tr}(B^\dagger T_{zm}B)/(N^3 Z_N)\)
with \(B\) held fixed, so no mass response of the distant current is
silently added. In the reflected setup let \(L=K_\beta^{1/2}S_mB\)
and \(L_m=K_\beta^{1/2}\dot S_m B\); exact source order gives
\[
 G_z=\frac{\langle L,Q_e L\rangle_{\rm HS}}{N^3 Z_N},\quad
 G_m=\frac{2\operatorname{Re}\langle L,L_m\rangle_{\rm HS}}{N^3 Z_N},
 \quad
 G_{zm}=\frac{2\operatorname{Re}\langle Q_e L,L_m\rangle_{\rm HS}}{N^3 Z_N}.
\]
Here \(Q_e\) is the exact diagonal \(q\)-ratio, and both vectors include
the full \(A_m\). Thus subtracting the normalization response gives
the signed centered covariance
\[
 \frac{G_{zm}}G-\frac{G_zG_m}{G^2}
 =\frac{2\,\operatorname{Re}\langle
   (Q_e-\mathbb E_pQ_e)L,\ L_m\rangle_{\rm HS}}{\|L\|_2^2}.
\]
For a nonreflected history the mass acts on each different half in
its specified order; this real covariance reduction need not apply.
The formula shows exactly what must be bounded when using a joint
rather than independent scalar shift, but does not estimate its
mass–gauge correlation in the near-pole family.

The joint source defect \(m\chi+L_{\rm transport}+K_{\rm transport}\)
is not a linear combination of these three scalar slot probes.
The local response obstruction supplies neither a thermal sign nor
a lower bound for that whole defect. No score claim.
