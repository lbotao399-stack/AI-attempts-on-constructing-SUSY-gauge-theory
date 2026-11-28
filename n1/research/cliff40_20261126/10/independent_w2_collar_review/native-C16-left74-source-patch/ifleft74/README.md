# C16 left74: exact source separation and directed oriented six-jet provider

Scope: pinned original 15-mark component, left 74 plus its four actual separator variables. Five source marks on left. Section 1 is an exact full-left decomposition, not a completed integral. Section 2 is a **genuine restricted left fixture**, holding the other 71 left odds at +e0, integrating three actual left odds and allowing the four original pins to have distinct noncentral coordinates. Its response is not a full-left or full168 assertion.

## 1. Exact full geometry and where to insert source
After correct allocation of four cross C1 centers to the right, the original left has 266 exact even-Haar factors: 174 unary, 80 binary and 12 ternary in left odds or common separator pins; plus 250 ordinary primitive incidences. The original five ±1 marks occur exclusively in three source-bearing C1 factors. Put p=p1=(5,3,4,3); v=(6,3,4,4), x=(5,3,6,3), y=(6,3,6,4). Each marked occurrence is in:
* (4,3,4,3): one active p link with phase −1. The two equal/opposite signed frozen marked links cancel identically in s, leaving fixed sum 3e0. Factor F(k²|3e0+exp(−s n)p|²).
* (5,3,4,4): active p,v both phase zero and +1. Frozen field A(s)=5e0+exp(−s n). Factor F(k²|A(s)+p+v|²).
* (5,3,6,4): active x,y both phase zero and +1, with same A(s). Factor F(k²|A(s)+x+y|²).
Six-jet source multiplication follows exact Leibniz. This gives actual full-left identity
    Z_L(k,s;p_1,..,p_4)=∫ H_bulk(k;p_1,..,p_4,v,x,y)
        ∏_{f=1}^3 markedF_f(k,s) dHaar(v,x,y)
with H_bulk source-free on full support, containing every unmarked original factor and the 71 other still-integrated odds. The s/kss slots cannot be separated from the common H_bulk normalization and score. There is no direct primitive edge x↔y; the exact original coupling is the retained C1 itself.

Holding just four p's, deterministic min-fill produces width 5 (upper for that order, not proven optimum). Among 74 elimination buckets, only 11 propagate source jets, including 3 of the 7 width5 buckets; other messages can use (Z,Z_k) only. Keeping the three source-visible variables free all the way to an explicitly formed seven-leg H_bulk is worse on this same rule: width 8. A dense radial width5 intermediate has 125^5 ≈3.05e10 grid cells (~488 decimal GB even for a single double interval), prior to angular channels or source slots. Recommended next contraction uses the width5 source-insertion schedule, certifiable actual binary/ternary low-rank factors or targeted directional projected width5 messages, not forming dense seven-leg H_bulk or claiming the fixed-bulk provider is enough.

## 2. Executable real oriented fixture
Fix the 71 residual odds at +e0. All original incident factors of the seven moving/conditioned odds are kept. Then the native scope really separates into marked unary p, marked p–v arm, marked x–y pair, and unmarked one-body profiles. The three integrated profiles are
    w_v(u)=exp(4ku)F_7(u)^3;
    w_x(u)=exp(4ku)F_3(u) F_7(u)^2;
    w_y(u)=exp(5ku)F_7(u)^2.
Here F_h(u)=F(k²(h²+1+2hu)), F(g)=Haar average exp(sqrt(g)q0). The four pin profiles have exp(3ku) each and F_7 powers 2,3,4,4; only pin 2 also has unmarked F_3. The individually pinned coordinates p_2..p_4 are source-free in this restricted fixture because graph audit proves no surviving marked-path links there. That is not true as an independent-factorization statement for full H_bulk.

For arm p–v at fixed p, rotate hidden angular coordinate around vector Im(p+A(s)). Its radial scalar dot distribution is uniform t∈[−1,1]. This average depends only on real part q_0 of p+A and squared imaginary norm. At s=0, q_0=6+p_0, q_0'=0, q_0''=−1, r²=1−p_0², (r²)'=−2 n·Im p, (r²)''=2. Use these in F, with a separate exact Haar projection at r=0 (amplitude first-squared 4(1−u²)/3). The genuine x–y pair retains t=cos(angle between its imaginary vectors), and common orientation gives squared first source argument (4/3)|Im(x+y)|² and second source argument 2−2(6+x_0+y_0). Neither pair is approximated by a product of marginal F values.

source.cpp uses interval polynomial F through degree24, direct exp through 48, and exact recurrence Legendre weights with rational root bracket check for actual 41 angular nodes. Radial Chebyshev-U inputs 125 and 131 are separately pinned original tables. Post angular parity, degree ≤144 per integrated radial (w factor degree ≤120, marked F≤24); 41 angular nodes also exceed required polynomial aperture. Explicit positive Taylor tails and conservative raw Z-scaled pads prove physical intervals. Native tests are:
* p1 real .6, axis projection +.8, other pins central: log_s in [.324901041098,.324901041520], log_ks in [.505372002295,.505372142377], log_kss in [−2.274825258969,−2.274824665752]. With projection −.8, odd terms flip sign; log_ss and mixed stay unchanged. With projection zero, mixed ≈−2.184312449. The individual marked p–v arm at +.8 has log_s≈−.087484853, opposite to the complete mark response.
* All four real components noncentral (.6,−.6,.6,−.6), cos(source,p1 imaginary)=.5: log_s≈.162450521, log_ks≈.252686036, log_kss∈[−2.206940810808,−2.206940343560]. Independent radial raw boxes overlap for all six jets.
* Actual pole p1=+e0, other three noncentral (−.6,.6,−.6): separate pole formula yields odd slots compatible zero and mixed∈[−2.451821402659,−2.451820896806]. Both independent raw banks overlap.
Nonzero first-source response at noncentral p directly confirms a right/left gluing implementation must retain the odd jets, even though they cancel in the fully rotated mean.

## 3. Replay in /tmp/c16-six.pPUqrn
    python3 ifleft74/legendre.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74/source.cpp -o ifleft74/source
    for n in 125 131; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74/source "$f" ifleft74/t41.txt 1 > ifleft74/raw$n.csv
      ifleft74/source "$f" ifleft74/t41.txt .6 .5 -.6 .6 -.6 > ifleft74/free$n.csv
      ifleft74/source "$f" ifleft74/t41.txt 1 0 -.6 .6 -.6 > ifleft74/pole$n.csv
    done
    python3 ifleft74/patch_geometry.py
    python3 ifleft74/verify.py
CLI non-default order after node files: p1 real, cos(source,p1 imaginary), p2 real, p3 real, p4 real. At p1 exact poles use literal 1 or -1. One Mac CPU; no GPU, sampling, score change or publish.
