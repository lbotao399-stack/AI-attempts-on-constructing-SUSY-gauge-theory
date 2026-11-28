# C16 rank-3 topology: third literal cycle and full 12-odd candidate

New odd f=(6,3,8,4), g=(7,3,8,5) close the original p2 arm into already released t=(7,2,7,5). The three actual h6 centers, in order p2–f–g–t, are (5,3,8,4), (6,3,8,5), (7,2,8,5). The original p2–w–e path remains present, and t feeds original rank-three h5 even V=(7,2,6,5) with b,c. Thus a genuine third connected cycle exists. 62 other left odds and all outside remain held, five original marked phases remain unchanged. Exact touching topology 59 C1 even factors, 49 primitive edges, raw thermal absolute cap 521. The newly active f,g profiles are exp(4ku)F7² and exp(2ku)F7⁴, respectively. t loses one prior F7 (now exp(3ku)F7³) and p2 likewise loses one prior F7. Code matches the newly reduced p2 native source-free factor instead of carrying it into raw forward comparisons.

## Canonical actual closure

Propagate the original l0 mode from p2, through h6/f/h6/g/h6/t, then one actual primitive spin kernel t–V. Keep the exact true t branch radial profile. The conditional radial matrix H' in the former t rank-three bank now includes this newly weighted t wave. This retains both h5/h6 loop branches, original marked h6s and all raw k duals. At t radial +/-0.6, ratio of incremental new/old l0 radial effects differs from a constant: certified [.989029340110,.989029360111]. 145/151 exact finite radial rules match all canonical four-source times six jet slots. Canonical perpendicular mixed finite upper -2.184310944494, true upper -1.643444702711 after both separate error payments below.

1. Original two-cycle closure angular remainder must be repaid on new graph: value estimate unchanged by positive transfer, thermal grade envelope <=289+4(l+i+j), and E=521. Tail costs .056609577034.
2. The additional physical arm non-monopole modes are governed by (2l+1)*a_l^3*b_l, where a_l is the actual native h6 bound and b_l is primitive at argument <=1. The previous pinned h6 proof if90_uniform_modes.py has a1<.043356 and a2<.0009452 from positive coefficient localization and explicit finite guards; above use [(2l+1)!!]^-2, primitive b1<.314 and above [(2l+1)!!]^-1. Three original h6 active factors, actual three odd profiles, and the last primitive give physical coefficient k score <=113+7l, so ratio derivative costs (226+7l) per mode. Exact value drift <.000076771517, k drift <.017887765265. At explicit even V, the actual tilted kernel equals monopole times (1+d) with these uniform d,d_k bounds. Same-law source lifting relative to the positive monopole law centers thermal score at E=289=4*(59−1)+49+8; open V only, both marked h6 remain integrated, fixed p1 unary cancels across the comparison. Physical source caps A,A_k,U,U_k=(1,5,5,257/8) unchanged. Normalized covariance/thermal shift estimate gives .484256664750 additional true mixed allowance. This calculation is pointwise in physical pin/source directions and not an averaging assumption over p2.

## Native wide radial arm shape transfer

For varying u2, retain positive l0 of this extra path at explicit V0=v. Write A(u,v) for the actual extra arm monopole, excluding common exp(5kv), and u*=−.6. Reuse u* closing bank for the proof reference but keep original p2→w→e arm fully variable. The factor A(u,0)/A(u*,0) is real, source independent and restored if comparing raw normalization; it cancels exactly from the mixed log derivative. The only reference error is ratio
     1+d = A(u,v) A(u*,0)/(A(u,0) A(u*,v)).
Evaluate actual degree(48,72) Bernstein A and k along new arm on full u2=[−4/5,−5/13], v=[−1,1]. First native F arm degree48 uses p2 stereographic range [1/3,2/3]; V primitive uses exp(kt v) and actual isotropic Bessel series. A positive shifted exponent evaluation supplies directed coefficients. The unshifted degree48 primitive exponential is exact under finite Gauss-Haar radial polynomial parity; shifted evaluation differs from it by the sum of their two uniformly tiny scalar Taylor tails (exp arguments <=2, h6 positive F polynomial g<=64, first omitted Bessel terms <=1/27!). That difference and its k derivative are covered by 1e−9 absolute normalized ratio guard, not assumed polynomial as a function of the moving internal t. All 3577 coefficient pairs agree between 145/151 and 18 independent raw direct boundary jets agree after exact chart rescaling.

The ratio's denominator is a separable positive rank-one Bernstein tensor A(u,0)A(u*,v), so numerator correction and denominator use same orders. Compute bound for d_k via the exact identity d_k=([N_k−D_k]−s[N−D])/D + d(s−D_k/D), with constant s=185 and independently bounded D_k/D; never use products of unmatched coefficientwise quotients. Final |d|<=1.561e−9, |d_k|<=5.1099e−8, mixed covariance cost <=7.655401e−6 over full u2 band. This row-shape proof allows near-exact wide transfer without 49 repeated source contractions through extra angular corridor.

## Replay
From /tmp/c16-six.pPUqrn:
    python3 ifleft74-cycle3/scout.py
    python3 ifleft74-cycle3/prepare.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle3/radial.cpp -framework Accelerate -o ifleft74-cycle3/radial
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle3/join.cpp -o ifleft74-cycle3/join
    awk '/^int main/{exit}{print}' ifleft74-loop3/radial.cpp > ifleft74-cycle3/canon.inc
    clang++ -I . -x c++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle3/profile.inc -framework Accelerate -o ifleft74-cycle3/profile
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle3/direct.cpp -framework Accelerate -o ifleft74-cycle3/direct
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-cycle3/radial "$f" > ifleft74-cycle3/all$n.csv
      grep '^bank' ifleft74-cycle3/all$n.csv > ifleft74-cycle3/raw$n.csv
      ifleft74-cycle3/join "$f" ifleft74/t41.txt ifleft74-cycle3/raw$n.csv 0 1 > ifleft74-cycle3/join$n.csv
      ifleft74-cycle3/profile "$f" ifleft74/t41.txt > ifleft74-cycle3/profile$n.csv
    done
    python3 ifleft74-cycle3/check.py > ifleft74-cycle3/verified.json
    f=native48_orbit_shell_sixth_4ax_input_145.txt
    ifleft74-cycle3/direct "$f" -4 5 > ifleft74-cycle3/check-profile-1.csv
    ifleft74-cycle3/direct "$f" -3 5 > ifleft74-cycle3/check-profile0.csv
    ifleft74-cycle3/direct "$f" -5 13 > ifleft74-cycle3/check-profile1.csv
    python3 ifleft74-cycle3/profile_check.py > ifleft74-cycle3/profile-result.log
    tail -n +2 ifleft74-cycle3/profile-result.log > ifleft74-cycle3/profile-verified.json
No Git, GPU or scoring. Not a claim for full left74 or native full168.
