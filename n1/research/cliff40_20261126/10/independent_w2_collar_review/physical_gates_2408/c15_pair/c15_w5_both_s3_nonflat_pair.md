# C15: explicit nonflat two-center opposite signs at the same complete χχ mark

Original N6^4→N2^4, L=3, AP bare m=0, fixed V and two external
angle marks, z=log 2, as in c15_w5_both_s3_contact.md
fa52f4161ab0d35411e23db59023a01e0b67f74acefec94ed9e800feb8fcd9c9.
Original October Patch.lean 1ba0ee683120d9355e9501b8139a31e8b8b752b8
102–185, Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,
and explicit finite Branches construction c633a43e8738d6b037cee617f82e84cb646ef742.
Use those stated finite KernelChoices (R=21, n=43^4,
frame_cut=1/(512 n²), predictor_cut=1/2, same penalty convention).
Original normalized complete source h as in
c15_w5_real_full_chichi_sign.md d8d33abdf654ddf4a09470fe03d74253af3e1ba7a6e38dc692b5ffd179953ffb.

Take actual U_e with a single noncentral defect
 q_e=((1−e²)+2e iσ1)/(1+e²)
on the original positive fine spatial edge (1,0,0,0)→(1,1,0,0),
where e=10^-22 (exact rational). Its gauge-equivalent comparison
U_e^g flips only the fine center at exterior coarse site a+e1 by
−I, not either of the two integrated centers. The AP Wilson
operator and lifted Pf are covariant; the gauge is central so
all adjoint links and h are literally unchanged by comparison.
All original tag likelihoods correspond exactly. Both inputs
are nonflat on six actual incident plaquettes, which have
nontrivial fundamental q_e or q_e^-1 and nontrivial adjoint.
No change of fixed V is permitted by this construction.

**Actual predictor error, every label.** Since ||q_e−I||≤2e,
each path of length k at U_e differs from identity by <=2ke
(telescoping unit quaternion products, even if a wrapped path
sees the defect several times). A usesMin test is a product of
two centered paths, each length ≤4R, and one full box route
of length ≤8R. Thus each test chord ≤32Re < frame_cut, and the
unique original minimizing frame rather than fallback is used
at every center. The identity trial frame costs at most
(16Re)²/2 because each box route has length ≤8R. In an actual
minimizer h, the term from the center to any chosen x and any
one particular order has weight 1/(24n²); its chord is at most
n sqrt(24)*16Re. Adding the direct center-to-x chord ≤8Re
gives each h(x) distance ≤88nRe from I. Each real connector
is a product of these endpoint frames and a length-3 fine
transporter, so its distance from I is ≤176nRe+6e.
Its weighted quaternion average M therefore differs from I
by at most the same, <1/2. Native usesBest holds. The exact
unit minimizer M/||M|| differs from I by at most twice that
bound, ≤600nRe=:delta. Pinned frame and bond weights are
uniform on their original full labels in this region. For
the flipped exterior, the same errors hold relative to its
flat gauge-transformed predictions by exact native covariance.
They also hold after either of the two integrated SU(2)
gauges (multiplication/inversion is isometric).

**Transfer including connected normalization.** In the two actual
center-Haar integration only 14 coarse labels touch the two
centers (6+6 external and the two shared). For each sign control
the change from its respective flat orbit exponent is ≤14z delta
uniformly across the two Haar variables; exterior common factors
cancel in conditional normalized moments. The oscillation of the
associated log density ratio is ≤28z delta, so the normalized
orbit TV is ≤tanh(7z delta)≤7z delta. This is the standard
tilt TV bound with normalized positive denominators. No bare
mixed angle contact exists on these distinct external edges.
The normalized linear scores S/z,T/z each have absolute value
≤1 and each varies pointwise by ≤delta. Thus changing the
normalized mixed contact (covariance of these scores in the
two actual center variables) costs at most
  (2 delta+14z delta)+2(delta+14z delta)<46 delta.
The terms are the perturbations of the joint moment and the
product of first moments. At e=10^-22, 46delta<1/10^9.
Using the two previous outward certified flat contacts, at
the first nonflat input the true connected contact/z² lies in
(0.00861330,0.00861332); at its gauge-equivalent exterior it
lies in (−0.01388362,−0.01388359). Both bounds retain the
actual full-center Haar normalization. Uniform strict branch
and sign margins also hold for smaller e (and by continuity
on open neighborhoods).

**The complete χχ mark is genuinely moved at this exact e.**
Use the previous exact real enclosure 2.526<h''(0)<2.527 for
this same defect. To avoid a merely asymptotic statement,
extend the charged-color sector rational transporter to
complex epsilon, lambda=((1+i epsilon)/(1−i epsilon))²,
with the opposite charge using its reciprocal. On the
circle r=1/1024, both differ from one by at most
w=4r/(1−r)². The changed single Wilson hop pair has norm
≤w (orthogonal spin projectors and two disjoint endpoint rows),
and the two off-diagonal Q blocks in augmented A together
have norm ≤w: a single cell row of weighted path differences,
denominators 9, dimension 81, has that norm bound even if
every shortest route changed. Hence ||A(ε)−A(0)||≤2w.
With prior ||A(0)^−1||≤17 and 34w<1/2, get
||A(ε)^−1||≤34 on this disk for both charges. The exact trace
of physical D_c=-3(A^-1)_bottom has complex modulus ≤1224
(the same bound also covers neutral color). It is analytic
and even in ε by exchanging the two charges.
Cauchy's bound gives
 |h(e)−h(0)−h''(0)e²/2|
     ≤1224 (e/r)^4/[1−(e/r)²] < e²/4.
Thus h(e)>h(0)+e² at the explicit e, and both genuine
nonflat exteriors have exactly this same moved h. The
mark difference under the central exterior flip remains zero,
so the sign pair concerns the fully normalized inner contact,
NOT the outer normalized response of h. It does falsify
deterministic assignment of contact sign by this full χχ
mark or adjoint data after both continuous center integrations.
No sampling, GPU, Git or Calendar.

