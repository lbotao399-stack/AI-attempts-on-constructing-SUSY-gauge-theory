# Complete interacting two-color exterior shell release, with strict negative connected correction

Same original C16 48→16 fixed signed stripe row0 and retained shell C1 (1,504 Haar-integrated even), halo B and all nonreleased even/odd exterior +e0. Preserve all 79 literal exterior source edges. Two full colors from the prior exact 16-color rule are cA=(1,0,1,1,0) and cB=(1,0,1,1,1), 64 actual V odd vertices each. All 128 selected are actually released for the joint case; no arbitrary partial picks.

Actual exact source graph: 48 genuine pair components (one from each color, one actual shared C1 factor each) and 32 singleton components. The components are exact factor-disjoint once every other odd is pinned; there are 624 responsive C1 factors and 30 responsive source edges. The other 49 sources remain in frozen local constants and retain their original derivative load. Among the 80 components there are 15 exact recipes by equality of full signed phase coefficient arrays and local direct exponential. Reuse within recipes only under mathematically identical polynomial jets; no clustering by approximate score.

## Correct connected expectation for the second complete color

After integrating C1, let one real connected pair bucket have G(a,b)=U_A(a)U_B(b)F_SHARED(a,b), where U_A,U_B include all true unary factors and actual direct exponentials. At fixed b0=+e0 define P_A(a) ∝ G(a,b0) dHaar(a). The exact additional second-color positive ratio is
 Z_AB/Z_A = E_{P_A}[ ∫U_B(b)F_SHARED(a,b) dHaar(b) / (U_B(b0)F_SHARED(a,b0)) ].
Its k and s jets differentiate numerator and prior-conditioned first-color law coherently. This is not the same as using ratio at a0 or multiplying independently normalized color responses. Singleton factors receive their genuine one-site release with other endpoints fixed. Entire first and second complete color configurations are computed as same-base four masks, with untouched constants canceling in changes; when aggregating the connected effect, singleton terms cancel identically and only genuine pair components contribute.

## Directed quantitative result, physical k=1

For each exact recipe, use the validated raw F degree24 and exp degree48 genuine series jets, exact radial Chebyshev-II 124 nodes (degree247) and relative cosine Gauss–Legendre18 (degree35). Per variable degree ≤8*24+48=240 when bounding uniform representative geometry; shared one factor's relative cosine degree ≤28. Unitary mark rotations and derivatives do not increase total spin polynomial degree; conditional orientation average uses true three-component n,m,n×m first-source contractions as prior independent pair proof. Both source-even and k derivative arithmetic directed; relative per factor raw Taylor error <2e−14 and finite product pad accounted with exact rational convolution and one shared denominator. Arguments of direct exponentials at fixed radial base ≤5, and source signs from original file. Real SO3 reflection sets odd s jets zero only after full affected component integration. Output exact log normalization changes use dyadic range reduction and positive atanh sum+tail.

Mixed derivative changes vs all exterior odds pinned, still with C1 even Haar:
- first color alone [1.8744899352,1.8745465632];
- second alone [0.1889394397,0.1889960674];
- both [2.0629541941,2.0630126907];
- **adding second AFTER first** [0.1884095068,0.1885208795];
- **connected correction** both−first−second in [−0.0005846852,−0.0004204356], strictly negative and independent-isolated shortcut invalid. Connected log partition effect [0.1032706877,0.1032706912], connected Hessian [−0.0062475255,−0.0062464883].
Full partial two-color exterior including actual frozen-rest source terms has mixed [−60.8059806224,−60.8059221257]. All six raw normalized jets appear in receipt. No extrapolation outside the specified pinned external law.

## Verified path to further complete classes

Build exact forbidden color masks from any center v with two different primal V-neighbors w1,w2: selecting all their color labels yields induced degree≥2. Exhaustive search of 16,384 masks containing both certified colors excludes 576 distinct forbidden pair/triple masks, leaves four compatible matching-width extensions. Unique maximum inside this **matching-only** policy has 224 vertices, adding two complete 48-vertex colors (0,1,0,0;0/1) whose 96 vertices are component-disjoint singletons from this chosen core and from each other. This is a verified graph extension, not an evaluated numerical third/fourth class and not global width lower bound. Other interacting class additions have ≥3-vertex connected component.

## Replay (Mac, CPU-only)

```sh
python3 native48_orbit_shell_twocolor.py > native48_orbit_shell_twocolor.json
python3 native48_orbit_shell_twocolor_nodes.py
clang++ -O3 -ffp-contract=off -fno-fast-math -std=c++17 native48_orbit_shell_twocolor.cpp -o /tmp/c16orbitshelltwocolor
/usr/bin/time -l /tmp/c16orbitshelltwocolor native48_orbit_shell_twocolor_nodes.txt native48_orbit_shell_twocolor_input.txt > native48_orbit_shell_twocolor_raw.csv 2>native48_orbit_shell_twocolor_raw.log
python3 native48_orbit_shell_twocolor_exact.py > native48_orbit_shell_twocolor_exact.json
python3 native48_orbit_shell_matching_colors.py > native48_orbit_shell_matching_colors.json
```

Prerequisites exact actual shell hypergraph/geometry and staged fixed-exterior 1504 fixture; no arbitrary draws or GPU/Git/publish. Directed 15-recipe run 4.17 s wall 3.69 user, max RSS 1,933,312 bytes. Remaining complete T(B), exterior coupling and full orbit sign open.
