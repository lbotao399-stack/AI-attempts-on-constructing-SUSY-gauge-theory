# Actual C16 left cut: second distinct native cycle

The native nine-odd restricted left cut, retaining the initial eight odds, has strict true kss ≤ −2.139644552564 at k=1,s=0 for all unit source axes with old perpendicular p1/p2 at radial +.6/-.6 and spectator radials +.6/-.6. 65 other left odds are still held, including original exterior as before. This does not inherit the earlier wide pin or joint radial domains.

Exact incidence search finds one and only one additional left odd that closes a second cycle in the p1 component: d=(7,4,5,5). Adds a genuine parallel path from a=(7,3,4,5) to c=(7,3,6,5), with C1=(7,4,4,5) and (7,4,6,5). The old path via b=(7,2,5,5) remains. Each of these four middle even pair kernels is h6, phase zero. Outer pair kernels v→a and c→y still h6. Freed d has same exp(3ku)F7³ isolated profile as b (independent Haar integration); a loses one old held F7 (now exp(2ku)F7³), c loses one (now exp(3ku)F7²). Current cut has 48 even factors +40 ordinary primitive terms, hence score 424; no added source mark and same 5 physical phases.

For both middle paths independently integrate the radial spin with its true profile: C_l = H_l diag(W_b w) H_l. At each (u_a,u_c), angular kernels are identical, but the parallel path *product* is formed before endpoint integration. In common Legendre convention K(t)=sum((2l+1) C_l P_l(t)), the projected 0 and 1 coefficients of the square retaining inner 0..2 are exactly C0²+3C1²+5C2² and 2C0C1+4C1C2. All carry original first k dual. Form H_l diag(W_a w) M_l diag(W_c w) H_l. This preserves angular and thermal coupling around both actual loops; not a disconnected independent score. Radial degree ≤264 at a,c (three pair factors degree48, at most three F7 single factors degree24 and one direct exp degree48), within 145 and 151 rules. Four tensor-axis checks in the old marked engine reconstruct all unit source axes by plane reflection; all 24 physical jet boxes overlap under independent rule orders.

## Conservative generic tail (no fitted constants)
Let r_l=(2l+1)!!^(-4), bound for a two-edge path coefficient relative to its l0. Outer pair of h6 has same bound. Define A=sum_{l≥1}(2l+1)r_l, B=sum_{l≥2}, C=sum_{l≥3}, and D2=sum_{l≥2}(2l+1)r_l². The Legendre Gaunt integrals are nonnegative and ≤1, and triangular. For l≥2, zero/nonzero terms force the latter index to equal l, so omission is ≤2D2+B A² in leading path units. For retained l≤1, an omitted middle label ≥3 must meet another ≥2, so ≤(1+3r1)2CB. Pointwise full positive bank is ≥leading times (1−2D1−A³), where D1 begins at l≥1; all nonzero terminal modes are conservatively subtracted. Each coefficient k score ≤170+4(l+i+j): four radial profiles ≤110, six pair kernels ≤10+2 degree each. Account for weighted geometric series in the exact checker. Raw relative errors ≤1.40334e−7 and 2.6105260e−5 (value and k). Source physical closure with all five marks and E=424 pays mixed error .044681245646. Finite upper −2.184325798210. No continuum new pin claim.

## Replay
From /tmp/c16-six.pPUqrn:
    python3 ifleft74-loop2/scout.py
    python3 ifleft74-loop2/prepare.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-loop2/radial.cpp -framework Accelerate -o ifleft74-loop2/radial
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-p1radial/forward.cpp -o ifleft74-p1radial/forward
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      python3 native48_orbit_shell_sixth_4ax_data.py $n > ifleft74-loop2/input$n.log
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-loop2/radial "$f" > ifleft74-loop2/raw$n.csv
      ifleft74-p1radial/forward "$f" ifleft74/t41.txt ifleft74-loop2/raw$n.csv 0 1 > ifleft74-loop2/join$n.csv
    done
    python3 ifleft74-loop2/verify.py > ifleft74-loop2/verified.json
CPU only, no samples/GPU/Git.
