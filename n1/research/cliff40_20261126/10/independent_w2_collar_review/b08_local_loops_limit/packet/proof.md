# Limit of full winding and a local color-Gram lower bound

Pins: original full SU(2) adjoint Wilson/AP action and B08 full winding Gram, #160 b033c513b8c4b56537e4ba3d836452cd22549b64; #166 2ba2f6970e4f4ab87f25911f5f1dcb94287b9151 retains the original mass endpoint a=1/2592, N>=36, 3|N. Write E(v)=Re <v,D(0)v>=(1/2) sum_mu ||(I-T_mu)v||^2.

On an isotropic N^4 torus, the winding scalar certificate cannot survive to all scales. The temporal (-adjoint) term of the local 3-by-3 G(x) has trace at most 6/N^2. Each spatial adjoint term has trace at most 4/N^2: an SO(3) rotation fixes its axis and is bounded by 2/N^2 on the other two dimensions. Thus tr G(x)<=18/N^2 and lambda_min(G(x))<=6/N^2 for every background/site, independent of plaquettes. For any N>=126 in the original family, 6/N^2<1/2592. This makes the previous sufficient certificate g>a impossible in that range, not a statement about the actual eigenvalues or actual Pfaffian sign.

Replace global windings by a local gauge-covariant object. For each unordered plane define C_mu,nu=T_mu T_nu T_mu* T_nu*, a zero-net-displacement unitary multiplication by a based adjoint plaquette. The AP seam signs cancel around the loop. Since I minus a product telescopes, setting d_mu=||(I-T_mu)v|| gives
    ||(I-C_mu,nu)v|| <= 2 d_mu + 2 d_nu,
    sum_mu<nu ||(I-C_mu,nu)v||^2 <= 24 sum_mu d_mu^2.
The second line uses Cauchy in each plane and the three appearances of each direction in 4D. Therefore
    E(v) >= sum_x <v_x,(I_spin⊗G_square(x)) v_x>,
    G_square(x)=sum_mu<nu (I-Ad(P_mu,nu(x)))*(I-Ad(P_mu,nu(x))) / 48.
This has no explicit 1/N^2 loss. If min_x lambda_min(G_square(x))>a then the bare negative endpoint Pfaffian is positive, by the same real spectral argument. Any convex combination with the previous winding bound is also valid; the two lower bounds cannot be directly added.

Local positivity needs noncommuting color structure: one plaquette always fixes a color axis, and very flat fields need a separate receiver. The check uses constant SO(3) quarter-turn links about three orthogonal axes (each admits an SU(2) lift) and the identity in the fourth direction. The sum of local plaquette Gram blocks is 5I + 11^T (the second summand is the all-ones matrix) at every site, so min spectrum(G_square)=5/48 and the fixed a is certified independently of N on this concrete, not low-action, background. This example merely demonstrates that the local screen is not structurally empty. It cannot justify excision of the near-flat or weak-curvature region, likely the critical regime; no actual law, probability, marked W/D endpoint or acceptance claim is inferred. To make progress, prove a separate low-mode control on the overwhelmingly relevant complement instead of refining a numerically tiny full-winding bound.
