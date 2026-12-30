# Independent negative-displacement dense check

Use the same archived endpoints and principal SU2 log, evaluate s=−.25, not a sign reversal of the physical coupling. A 257-point grid on [−.25,0] and Lipschitz derivative bound gives collar caps d(V)≤.000424311450, d(PdagV)≤.000697360717, d(P)≤.000651437668; support margin .00346930595 >0. From exact flat symbol kernel gap 1.0131507639, Weyl plus inherited H′ derivative bound .5395409345 gives global negative-segment H gap ≥.8782655303. Same projector Sylvester bound and initial singular D gap gives lower D singular value .2770405884. Strict support and nonsingular branch on both sides of s=0.

Actual dense sign projection at −.25 completed in 266.874s (2 threads). Hgap1.0113697935,index0,minA.1179031845; literal centered solve residual4.26e−16, chirality error3.33e−15, block skew1.33e−15.

At s=−.25 versus +.25, direct canonical connected F/s²=1.422328270354e−10 versus1.352704667011e−10; symmetric average C2 estimate1.387516468683e−10, symmetric odd slope C3 estimate−1.392472066851e−11. These differ from exact analytic derivatives by −0.138% and −0.553% magnitude respectively. Full F/s²=1.438462994552e−10 versus1.361124637479e−10, symmetric average1.399793816016e−10 (−0.151%), slope−1.546767141453e−11 (−0.603%). The local-only slope−1.543042590995e−12 differs by −1.048%. Relative w vector error from first-only vs second-order analytic model at negative s: .038910→.002607. This independent nonzero negative-versus-positive comparison confirms cubic sign and predominantly smooth analytic curvature corrections without relying on interpolating fit.

Files:
- `negative_geodesic_944872.py` SHA84e595470ba629bbfed1dc5cd9a26c0613393ea1f06cbfcbf1994aeb36979d85
- `negative_geodesic_944872_support.npz` SHA42c86333bfad341549261dd2a31e7fbb7833f44f53b19ec8edcd218d160c996c
- `negative_geodesic_944872.npz` SHA2558c0aa7451ecc021037e9482869505a973e7ee86ded4a950ce15e6a41d4dd9
- `negative_geodesic_944872.jsonl` SHA79b624ac3a01034142d97518f96a407ca6d293ae96fb140a0b5e7f2310d40c66

No physical normalization, coupling expansion, continuum, nonperturbative coefficient, gauge average, independent equilibrium sample, or grade claim.
