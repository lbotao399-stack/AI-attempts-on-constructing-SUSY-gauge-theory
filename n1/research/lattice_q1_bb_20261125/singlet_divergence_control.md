# Exact divergence column for singlet bb matching

This is a finite-spacing **operator identity and tree-level matching test**.
It does not extract Q1(bb) or evaluate a Wick sum.

Let T_mu transport the adjoint field at x+a e_mu back to x, including
the field's boundary sign. Write d_mu = (T_mu - T_mu^(-1))/(2a) and
A_mu = (T_mu + T_mu^(-1))/2. The color pairing is bilinear, not
sesquilinear. The scalar centered difference delta_mu on a paired
field has the product of the two boundary signs. Then

    delta_mu <f,g> = <d_mu f,A_mu g> + <A_mu f,d_mu g>.

Expanding the right hand side cancels both opposite-shift terms.
For each same-shift term, invariance of the pairing cancels the
common parallel transport. The rule is exact on an odd field paired
with an even field; it contains no Grassmann exchange.

For J_nu = <lambda,d_nu b> define

    V_D = delta_mu J_nu - delta_nu J_mu,
    V_N = <d_mu lambda,d_nu b> - <d_nu lambda,d_mu b>.

Then the exact difference is

    V_D - V_N = <lambda,[d_mu,d_nu]b>
      + <d_mu lambda,(A_mu-1)d_nu b>
      + <(A_mu-1)lambda,d_mu d_nu b> - (mu <-> nu),

where the last antisymmetrization applies only to the two average
terms. Assemble the complex frame by linear combination of the
component identities; a complex direction is not itself a lattice
shift. The commutator transports from the corner along two different
paths, so the continuum identity [D_z1,D_z2]b proportional to [b,b]=0
does not make the lattice commutator vanish pointwise. The average
terms in one direction cancel after summation over that direction if
the pairing is periodic there: summation by parts uses d_mu^* = -d_mu,
A_mu^* = A_mu and [A_mu,d_mu]=0. Do not use periodic telescoping in
an antiperiodic direction.

The exact compact-link replay uses the four oriented plaquettes of
the usual clover on a 4x4 spatial slice. Set U_1(0,0)=(3+4i)/5,
U_3(1,1)=(3+4j)/5 in unit-quaternion notation, with all other links
identity, and take the color amplitude of lambda to be i. With a=1,
the spatial sums are V_N=-8/125, V_D=0 and commutator contribution
+8/125. The script verifies the full local identity at all sites and
also checks all pairs of boundary signs with nonconstant fields.

## Rank-two free test on the original thermal box

Divide out the common curvature and spinor factors. Put
s_mu(k)=sin(a k_mu)/a and write
u(k)=s_1(k)+i s_2(k), v(k)=s_3(k)+i s_4(k). In the convention
with the two factors of i from differentiation included, let
W(k,q)=v(k)u(q)-u(k)v(q). For b momentum q and gluino momentum p,
the naive wedge is W(p,q) while the divergence is W(p+q,q).
Measure the residual V_R=V_N-V_D separately.

At a=1 on 4^3 x 6, use q=(1,0,1,0) and p=(+/-1,0,0,1) in pi/2 units.
These satisfy the periodic gauge and antiperiodic gluino assignments.
The direction-3 external gauge polarization gives F_13 nonzero.
The rows, ordered as (V_D,V_R), are (1+i,-2) and (1+i,0). The determinant
is 2+2i, with the common stripped factors withheld. In a two-column
fit, after all other contributions are independently subtracted, the
second row fixes the divergence coefficient, while their difference
fixes the residual coefficient. This rank result does not establish
that these two operators exhaust same-quantum-number mixing.

For fixed physical momenta a->0, W(p+q,q)-W(p,q)=O(a^2); the linear
term in q cancels by antisymmetry. At momenta of order 1/a, both
the divergence and residual can instead have the same order in a.
Smooth-field improvement therefore does not justify discarding V_R
before renormalization. The exact dressed V_D insertion must retain
the factor i sin(a k_mu)/a at total insertion momentum k, not the
derivative symbol at p. Keep nonzero k in the collision test.

Run: python3 divergence_replay.py.
