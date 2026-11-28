# Actual third-arm first angular mode removes the main C16 transfer loss

Same true 12-odd native third cycle, extra arm p2–f–g–t–V, original five source marks, 62 other left odds and exterior held. On entire independent p1 radial [-3/5,3/5], p2 [-4/5,-5/13], arbitrary relative p2 orientations and unit source directions, new certified true mixed upper **-0.568120334421**. Prior -0.097260967656 used an unnecessarily generic first-mode bound; graph, numerical fused sign, p3/p4 spectator separability and underlying partition comparison unchanged. No claim for full left74/168.

## Actual first-mode projection

The extra arm's positive conditional eigenvalue A_l(u,V0) is the original three h6 angular convolution followed by the actual primitive t–V. The prior proof paid for all l≥1 through uniform worst-case factors. This proof replaces exactly l=1 with the jointly projected true kernel, retains its physical k tangent, and still charges all l≥2 terms with the previous factorial/angular support bound.

At first h6 edge, angular eigenvalue H1=E_tau[tau F(k²g)] where g=a+2 r_p2 r_f tau and tau uniform in [-1,1]. Integration by parts gives H1/r_p2=r_f E_tau[(1−tau²) ∂g F(k²g)]. Use finite positive degree23 derivative, then multiply by the physical homogeneous D to obtain degree48 numerator over D^24. Physical k dual in each original F monomial n remains 2n, including its derivative in g. The two remaining h6 kernels are actual mode 1, not free kernels or generic ratios. Last primitive E1(k r_t r_V)/r_V starts at k r_t/3, and its recurrence multiplies by k² r_t² r_V² / ((2j+2)(2j+5)), with exact 1+2j physical k coefficient. Positive Bernstein factors supply the same degree72 after restoring the exp(u_t V0) slot. Thus its degree(48,72) coefficients are actual A1/(r_p2 r_V) on the same physical u2/V chart as A0. Endpoint square roots factored away are restored in bound by r_p2<.924, r_V≤1. At r_V=0 the restored true first mode is zero.

At both independent native radial rules, all 3577 value/k rows intersect. At p2 radial -4/5,-3/5,-5/13 and V0 -3/5,0,3/5, a distinct direct H1,H1,H1,primitive1 matrix chain gives all 18 raw value/k interval overlaps after actual external radii and chart denominators are restored. The same finite positive F and shifted-exp aperture bounds already proved for the monopole apply here; at most 1e−11 value and 1e−10 derivative guards in the reduced normalized coefficients are counted. In particular shifted exponential differences versus the single unshifted degree48 Gauss-Haar polynomial need only uniform finite tail, not an exact polynomial in t after sign-dependent exponent shift.

## Signed derivative and paid angular tail

Let N be the reduced first-mode polynomial and D the original same-law strictly-positive A0. Use common degree(48,72) coefficient ratio for N/D. Independently enclose D_k/D in [b-r,b+r], and use the exact derivative identity
    ∂k(N/D)=(N_k-bN)/D + (N/D)(b−D_k/D).
This uses a constant b and directed products of function intervals, never multiplies two separate same-index coefficient quotients as if they were closed under mixing. Add physical factor 3 r_p2 r_V for angular P1. Entire missing mode contribution after l≥2 is ≤.000002849116 in value and ≤.000010631943 in k. Original same-law covariance transfer (E=289, unchanged A,Ak,U,Uk caps) now costs **.013397297985**, not .484256664750. Leaving the inner angular .056609577034 and wide arm radial .000007655401 unchanged, actual wide product first-mode-improved sign is **-0.568120334421**. No interpolation of the conditional source, new production action, sampling or scores.

## Replay
From the supplied native packet root, after restoring auxiliary file extensions:
    D=ifleft74-cycle3/firstmode
    python3 $D/make.py
    clang++ -I . -x c++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/first.inc -framework Accelerate -o $D/first
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/direct.cpp -framework Accelerate -o $D/direct
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      $D/first native48_orbit_shell_sixth_4ax_input_$n.txt ifleft74/t41.txt > $D/prof$n.csv
    done
    f=native48_orbit_shell_sixth_4ax_input_145.txt
    $D/direct "$f" -4 5 > $D/direct-1.csv
    $D/direct "$f" -3 5 > $D/direct0.csv
    $D/direct "$f" -5 13 > $D/direct1.csv
    python3 $D/check.py > $D/verified.json
