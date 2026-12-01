# Flat bosonic fields do not bound the signed C14 reduced gap

On the [original finite thermal Wilson torus](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md), choose every fundamental link to be the identity except the temporal seam links, all equal to the same H in SU(2). Every plaquette is exactly the identity: a seam plaquette traverses H and its inverse at adjacent spatial locations. In particular the pure Wilson plaquette action and all local curvature tests are exactly those of the identity field. The noncontractible thermal holonomy is not fixed by those data.

Let Ad(H) rotate through π−ε about a color axis, with 0<ε<π. The gluino transport includes the antiperiodic seam sign, so the full signed temporal holonomy is −Ad(H). Its eigenvalues on the neutral and two complexified charged lines are −1 and exp(±iε), respectively. Reversing the convention for traversal only interchanges the two conjugate charged phases. If temporal period is N, the allowed temporal momenta are (2πj+φ)/N, where φ=π or ±ε according to the color line. Spatial momenta are periodic. No exact parallel mode is present for ε>0.

The scalar Wilson covariant difference K and the full massless Wilson stencil on each momentum/color line obey the exact dispersions

    K(p) = sum_mu [1−cos(p_mu)],
    D_W(0,p) = K(p) I + i sum_mu gamma_mu sin(p_mu)
               (the opposite Fourier sign changes only the sign of i),
    D_W(0,p)* D_W(0,p) = [K(p)^2+sum_mu sin²(p_mu)] I
      = [2 sum_mu u_mu + 2 sum_(mu<nu) u_mu u_nu] I, u_mu=1−cos(p_mu).

The minimum occurs at zero spatial momentum and |p_t|=ε/N on a charged line. Thus the reduced K gap equals 1−cos(ε/N), and the reduced massless singular gap equals 2 sin(ε/(2N)). Both are positive for ε>0 but tend to zero at fixed N as ε tends to zero. At ε=0 the two charged holonomy modes become exact parallel modes and must be excluded before recomputing the reduced gap; the example uses ε>0 rather than counting those kernel modes. The identity-link field instead has all signed phases π and K gap 1−cos(π/N) on the same torus.

This is a deterministic obstruction to borrowing a uniform coercivity bound from pure bosonic plaquette data or an untwisted scalar estimate. It does **not** show a negative Pfaffian, give a weighted probability of these fields, or disprove C14. In fact the exact nonzero mode eigenvalues at a shifted real mass have imaginary spin splitting when sin(ε/N) is nonzero, so a small real-part or singular gap need not imply a real-mass crossing. The signed transport convention and positive-mass oriented Pfaffian are not modified by the construction.

Reproduce: `python3 c14_flat_thermal_holonomy_gap.py`. The script constructs rational unit phases, algebraically checks the gap identities and displays their finite-size values.
