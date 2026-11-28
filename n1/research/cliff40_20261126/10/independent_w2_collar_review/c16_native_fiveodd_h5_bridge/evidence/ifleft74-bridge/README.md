# Native left74, actual five-odd two-pin bridge

This is a wider exact-topology restricted left bank: five actual left odds integrated, one explicit actual even midpoint integrated, 69 other left odds and the original outside held at +e0. All five original left marks retained. The four original pin variables remain inputs to the restricted law; the checked two interacting pins have radials +.6/−.6 and collinear imaginary directions (relative orientation ±). Pin 3/4 radials +.6/−.6 enter original source-free profiles. This is neither a full left74 nor a 168 sign result.

## Native change from the old three-odd fixture
Open z=(5,2,5,3) and w=(5,2,7,3). Original C1=(5,2,6,3) changes from an x unary to a true shared rank-three Haar node e with fixed field h=5 and three + phase-zero primitive incidences z,w,x where x=(5,3,6,3). The distinct h6 C1s (5,2,4,3) and (5,2,8,3) link z to p1 and w to p2. Remove exactly one held F7 at x, p1 and p2. No internal primitive besides the native midpoint and the two even-mediated arms; no extra edge between x and its marked partner y=(6,3,6,4). Both z,w have genuine source-free profile exp(2ku) F3(u) F7(u)^3. The marked p1 unary, p1→v arm and x→y C1 remain unchanged. Topology checked by geometry.py against original half-cut and sites, not inferred from similarity to the right half.

## Exact source angular pruning
First integrate y using its original positive radial profile while holding x. At s=0 the normalized angular coordinate is mu=n·Im(x)/|Im(x)|, with n the same source axis for all marks. If a=|Im(x)|, b=|Im(y)| and t the relative angular dot of x,y, the marked C1 arguments averaged over the hidden azimuth are:
    g_s = −2 mu (a+b t),
    g_ss = 2−2(6+u_x+u_y),
    E_phi(g_s²)=4[mu²(a+b t)²+(1−mu²)b²(1−t²)/2].
Thus Z and K are scalar; S and KS are exactly degree1; SS and KSS exactly degree0+2. Decompose SS0=(SS_parallel+2 SS_perp)/3, SS2=2(SS_parallel−SS_perp)/3. The original primitive x→e is diagonal in these three degrees, with radial transfer at degree m its actual modified-spherical-Bessel coefficient p_m.

Each outside arm is the radial contraction of h6 and primitive through native z or w. Write A_l and B_j for that arm's genuine Legendre coefficients at shared e radial, times respective bridge profiles. Relative reversal of p2 multiplies B_j by (−1)^j. On either common axis, the sole e angular contraction for source degree m is
    C_m = SUM (2l+1)(2j+1)(−1)^(j*rev) A_l B_j G(l,j,m),
with G=(1/2) int P_l P_j P_m, exactly factorial Gaunt (zero-m squared Wigner). For m=0 keep j=l; m=1 only |l−j|=1; m=2 only |l−j|=0 or2 subject to l+j≥2. At side cutoff L=6, precisely 7+12+16=35 of 147 nominal slots are legal. k differentiates all native coefficients by products. No relative-orientation averaging between arms or setting every mode to zero. Angular direct Gaussian and the separately compiled factorial Gaunt code are independent reductions of the same raw finite rule.

At fixed F and primitive Taylor apertures, checked common-axis contraction needs O(N²(T+L)) arithmetic plus O(NL) for the Gaunt outer closure, and O(NL) storage. Here N radial nodes, T local angular quadrature, L arm cutoff. The source coefficient transfer has fixed three angular degrees. This replaces dense N^5 bucket shape only for the actual branch class shown here; global cyclic width-five buckets elsewhere still need their own directed projected factors/certificates.

## Error and independent replays
Common-axis Gaussian lateral source polynomials are exact on the accepted node aperture. Fixed positive h6 F polynomial degree24; primitive uses exponent uv degree24 and angular Bessel levels through 12. After angular parity the largest radial degree is <230 (bridge z/w: own 144 + h6 ≤24 + primitive ≤54; midpoint exp ≤48 plus three primitive legs ≤54 each). Three source angular modes also respect degree/radial parity because monomial projection onto l pulls out the corresponding endpoint imaginary-radius power. Both 125/131 radial and 41 exact finite angular rules cover the resulting polynomials.

For exact primitive p_l/p_0 ≤ 1/(2l+1)!!, termwise Bessel ratios prove it uniformly. The exact h6 itself is two primitives through an even Haar spin; diagonal projection with a positive radial weight bounds its mode ratio by this squared. Each side arm therefore has |A_l|/A_0 ≤ [(2l+1)!!]^(−3), likewise B. The total nonconstant pointwise amplitude is <.12 of A0. Each coefficient's uncentered k score is bounded by 42+3l from 30 on bridge unary profiles, h6 field and three primitive scores (primitive each ≤l+2). The first omitted side-mode tail plus geometric remainder yields <4e−18 value, <3e−16 raw k per arm, before source multiplication. verify.py incorporates these, finite F/exp/Bessel tails and generous 1e−9·Z raw padding. Conditioning on the original normalized source do not use covariance independence; use pointwise marked count5 and conservative thermal envelope500.

All six raw intervals overlap across **four** replay banks (angular 125/131 and factorial Gaunt 125/131), 16 windows. With source aligned to p1, flipping only p2 imaginary direction changes network log_s from [−3.369762e−5,−3.369561e−5] to [2.299448e−6,2.301449e−6]; log_ks also flips. The full restricted response stays near −2.27486474 in both cases. The relative mixed response difference is **not** resolved (enclosure contains 0). Both thermal and odd jet rows remain available for real same-separator gluing. Demonstration uses actual two free p1/p2 boundary configurations, not fake independent moment samples.

## Replay
From /tmp/c16-six.pPUqrn:
    python3 ifleft74-bridge/geometry.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-bridge/run.cpp -o ifleft74-bridge/run
    clang++ -D DIRECT_GAUNT -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-bridge/run.cpp -o ifleft74-bridge/run-gaunt
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-bridge/run "$f" ifleft74/t41.txt > ifleft74-bridge/raw$n.csv
      ifleft74-bridge/run-gaunt "$f" ifleft74/t41.txt > ifleft74-bridge/gaunt$n.csv
    done
    python3 ifleft74-bridge/verify.py
One CPU, roughly 2s per bank on this Mac. No sample, no GPU, no Git.
