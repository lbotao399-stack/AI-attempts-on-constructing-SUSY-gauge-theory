# Absolute weight of the restricted Cartan Ward tube

The open neighborhood in [the Cartan Ward calculation](cartan_holonomy_ward.md)
has a zero of its own restricted ratio. This note compares the actual
mass-independent tube chosen there to the full original signed AP
normalization. Let \(V=N^4\), \(\beta=4\log N\), and retain the whole
bare mass cap.

When the un-gauge-saturated tube is taken with the stated maximum chord
radius \(\rho=\exp(-C_0V)\), every link is within \(\rho\) of the same
fixed maximal torus of \(SU(2)\): the seed histories, their center signs,
and all four added diagonal holonomies lie in that torus on every link.
The \(\rho\) tube about this circle has normalized Haar measure \(O(\rho^2)\)
by the two transverse quaternion coordinates. No counting of seed or
holonomy labels is needed. Hence the entire tube has product Haar
volume at most \((C\rho^2)^{4V}=\exp(-cV^2)\). The full gauge
partition is bounded below by \(\exp[-CV\log(1+\beta)]\) by putting
all links in balls of radius \(\beta^{-1/2}\) about identity; each
plaquette then costs \(O(1/\beta)\) in the action. Use the whole-cap
signed comparison \(Z_m\ge e^{-CV} Z_{\rm g}\) and the finite Wilson
matrix norm bound \(|p_m|\le e^{CV}\). The integral of the absolute
vacuum over this tube divided by \(Z_m\) is therefore still
\(\exp(-c' V^2)\) for large \(N\). The same estimate applies to any
fixed native undivided degree source coefficient with polynomial row
norms, by the exterior cofactor bound from the bounded Wilson matrix.

A gauge-saturated version has a weaker but likewise negligible
upper bound. Each seed elementary plaquette, including all center
signs, is within \(C/N\) of \(I\) or \(-I\): the electric pulse
angle is \(O(1/N)\), the magnetic flux angle \(O(N^{-2})\), and the
flat Cartan twists add only global holonomy. This property changes
by \(O(\rho)\) on the tube and is invariant under arbitrary local
gauge rotations. Select a fixed positive-density family of
parallel plaquettes with distinct private links not appearing in
any other selected plaquette. Under the true pure Wilson law
each such central double-cap event has conditional probability at
most \(C(1+\beta)^{3/2}N^{-3}\) for any frozen exterior, by the
staple density bound of [mask crowding](LOG_MASS_CURVATURE_MASK_CROWDING.md).
The private-link tower multiplies these bounds. Thus the saturated
tube has pure probability at most \(\exp(-cV\log N)\); the same
whole-cap pressure bound and crude undivided source envelope preserve
that rate up to a smaller \(c\) in original signed normalization.

These are absolute contributions, not relative estimates on the true
signed Ward numerator or determinant. They show that the particular
restricted root cannot be lifted by merely declaring its neighborhood
typical, even after gauge saturation. The full complement can cancel
in the original Ward projection and its result has not been computed.
