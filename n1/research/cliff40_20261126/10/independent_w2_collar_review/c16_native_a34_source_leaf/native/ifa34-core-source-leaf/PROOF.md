# Native source-bearing left core elimination joined to physical G7

Integrate free y=(6,3,6,4) over full original SU(2) Haar. Its literal eight owned factors are five ordinary fixed + spokes, one F7 even, unmarked H6 even (6,3,6,5) to c=(7,3,6,5), and native source-marked H6 even (5,3,6,4) to x=(5,3,6,3), the actual frontier of G7. None of these eight factors is owned by the G7 supplier. Current local result retains x,c and source axis n; the rest of core18 is not integrated. Arbitrary rational unit input to these two quaternions and arbitrary rational unit 3-vector n are supported.

## Original native phase and six raw jets

The two native even weights are F(k²H), F(k²G(s)), where H=||6e0+c+y||² and G(0)=||6e0+x+y||². Actual marked fixed background is five +e0 and one +e^{-s n}; the true derivatives are G_s=-2 n dot Im(x+y) and G_ss=-10-2(x0+y0). The unmarked y weight is exp(5k y0) F(k²(50+14y0)). At fixed y, source derivatives in marked factor are F' G_s and F'' G_s²+F' G_ss at k=1; keep the full k derivative of all sources and weights. In the finite F series, differentiation in s leaves the factor k^(2j) on every term, so all six thermal duals are weighted by original 2j. There is no ambient-source averaging.

For y=(u,sqrt(1-u²) omega), the true angular sphere moments involve the three vectors (2 Im x, 2 Im c, n). Use the exact three-projector Gaussian Wick recurrence divided by (total_degree+1)!! at even parity, including h=0/1/2 powers of source direction. This is a finite spherical integration identity, not Gaussian substitution of the physical bath. After parity radial terms are polynomials; finite degree <=120 for all six slots, so both native directed 145/151 Haar quadratures integrate exactly before finite physical tail bounds. Real F derivative tails are derived on arguments [0,64] through degree24 (up to second derivative), exp tail on [-5,5] through degree48, and all composed slot errors are padded by 1e-16 times physical Z for nonthermal and 1e-13 times Z for thermal jets.

## Actual directed values and symmetry

Use physical shared x=(3/5,4/5,0,0) and c=(5/13,0,12/13,0). At source e1, local B~22.22663677905, A~-.0874076997330, D~-.106140546173, C~-.691358412357 and native J=∂k∂s² log Z encloses **[-.857613807332,-.857613807311]**. Each raw interval independently overlaps across 145 and 151. Source reversal −e1 flips just S,M and leaves all even slots; source e3 is orthogonal, so first source and its thermal derivative are zero by actual shared angular reflection (rounding interval includes zero), with J enclosing [-.856105051050,-.856105051028]. These are different actual directions on native source geometry, not an arbitrary fitted source amplitude.

## G7 receiver

At the same original x, combine the complete sharpened source-free G7 interval with this native-sourced six-jet message. Its normalized conditional response at fixed boundary is exactly the local source response by multiplicativity of the raw partition and a source-free G7 factor. This cancellation **does not** allow omission of its thermal raw terms:
    M_join = Z_G7 M_y + K_G7 S_y,
    T_join = Z_G7 T_y + K_G7 U_y.
In the true common units (divided by cap Haar mass cubed), K_G7 S_y is strictly negative, enclosing about [-1.598219e102,-1.589327e102]; K_G7 U_y encloses about [-1.250155e103,-1.243199e103]. Other raw slots also use exact product. This demonstrates one genuine source-bearing integration with a true G7 thermal message, not a complete A34, island posterior, or global sign theorem. In later x,c or outside integration the local log cancellation cannot be pulled through averages; the complete raw jets are the required interface.

Replay:
    cd the restored original C16 replay tree
    bash ifa34-core-source-leaf/run.sh
Callable exact rational unit inputs in order x quaternion, c quaternion, n:
    python3 ifa34-core-source-leaf/check.py 3/5 4/5 0 0 5/13 0 12/13 0 1 0 0
No Git, samples or scoring.
