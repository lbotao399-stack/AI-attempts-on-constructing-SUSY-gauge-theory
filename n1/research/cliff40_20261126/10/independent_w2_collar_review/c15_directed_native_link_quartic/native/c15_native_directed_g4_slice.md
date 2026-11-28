# C15: strict negative generated quartic on the entire original conditional SU2 link

Same actual nonflat exterior 1, full native intercell e=((0,1,0,0),axis1), original .003 cap chart, N6→2 AP positive lifted oriented Pf, m=-1/2592,b=1,beta_W=8,z=0. Original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 and NOTE15 17afe8b9a789252b287ff4faab11af546ad16052. Prior exact Q/mass certificate d2ab244feb9c433fc6f3908a13e22cffbd7c07bf487bbbcee1125b73705ccbda and projected native residual a62622d370e23c4e392cfb01e611547b4aa633044fbae87197e1cf2b0d6ce5f4. All values refer to ONE conditional physical exterior, not all cap/intercell coordinates jointly integrated.

Outward summary on exact conditional native W Pf using 41,912-node positive mixed-degree exact polynomial rule and same error budget:
* P=E(|A03_jk|²+|A02_jk|²) in [1.17606,1.59361]e−7.
* Q=E N² in [2.81989,2.94960]e−6, tighter re-evaluation of same prior Q.
* Var(M) in [9.26443e−7,1.00077e−6].
* |E N|<1.96568e−5.
* True generated conditional G4 in **[−1.90555e−6,−1.65937e−6]**, a strictly negative integrated result, not tiny point evidence.

Same original spin/color ordered quartet (j0,j1,k2,k3). Every conditional root at z=0 is EXACTLY uniform; off-diagonal color means vanish purely by global root integration at fixed physical v, even for a symmetry-breaking fixed exterior. Thus exact connected conditional quartic is P+Cov(X,Y)=P+Var M−E N²+(E N)². Do not set E N=0 using the prior full-law reflection; fixing the rest of the exterior need not preserve that reflection. Current interval explicitly pays the nonnegative (E N)² term, even though its numeric proposal happens very small.

For each original field v use the exact perpendicular frame contractions for M2=A02 and M3=A03 (spin 3 via original anti-linear B and C row0, matched reference) and center M around literal a=.672:
    Eroot (M−a)² = ((tr H+tr J)/6−a)²
                   +(tr H0²+tr J0²−tr H0 J0)/30.
Track mean shift and subtract its square ONLY after same-law averaging. Source error from fixed-point original AP Green residual plus projected fourth-order expansion <1.866e−5. Uniform source perturbation changes sqrt(P), sqrt(Q), sqrt Var by sqrt2·epsilon, epsilon, epsilon respectively, using distance to constants for variance. Exact weighted trace Pf polynomial sensitivity <.000162 from prior proof, plus positive Wilson tail <4.21e−16; apply normalized density factor [1−.0005,1/(1−.0005)] to nonnegative moments, INCLUDING variance by taking infimum under fixed real centers. Bound |E N| through actual source error, direct floating budget and weight deviation times E|N_hat|<.002; rational interval arithmetic and exact integer square root for outward endpoint guard. Numerical budget to account node/proposal arithmetic is 4e−11 absolute for P and Q, 6e−11 for centered variance (sources unchanged vs previous Q checker; extra operations only 3×3 contractions and signed centered mean). Both compared to much larger directed native inverse error. This certifies strict negative even with a generous inverse/input radius; no dependence on empirical convergence or term cancellation.

All probability nodes remain true SU2, no distribution changed. Root-exact angular degree 24, radial degree 247 including positive Wilson approximation. Rational Legendre sign bisection and interval trig outward node weights exactly as prior checker. Replays local: OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 "$HOME/miniconda3/bin/python" -I -B -W error directed_native_G4.py . Original fixed-point source verification package adjacent. No statement for z=log2 at asymmetric fixed exterior (odd source means there differ), full measured positive selected law, original unlifted signed continuum, or official C15. No push.
