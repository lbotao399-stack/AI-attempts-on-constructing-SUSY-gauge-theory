# C16 complete fifth-color conditioned Haar release: 224 → 256 native odd spins

Frozen object: original C16 48→16 row0 stripe (0,1), k=1, s=0, native first shell. All 1,504 C1 even spins remain Haar. Goal is the full 79-mark common-source derivative of the fixed exterior with 256 chosen V odd Haar variables, not the full orbit over the complementary odd/even spins.

## True roster, source incidence, and normalization

The generator rediscovers the connected primal components from every original C1 eight-spoke incidence and the literal fifth color (1,1,0,1,1), rather than copying the first tested 20-block. Exact components: 96 preexisting singletons and eight width-two size-20 blocks. Each of the latter gains four distinct formerly pinned odds, touches its own 74 C1 F factors and 66 explicit outside-C1 spokes, has eight true cycle bonds and six true auxiliary ternary decorations. No C1 factor spans different components. Other common fixed variables remain the exact e0 boundary. The geometry JSON includes all 160 block spins, all 32 prior-pinned identities, every original marked oriented spoke with sign and phase, the actual cycle ordering, and numerical source coefficients. The sorted minima and verified native source counts are:

| ID | Minimum odd site | Native marks | Fifth-color release contribution to global log kss |
|---|---|---:|---:|
| 0 | (0,9,6,2) | 0 | exactly 0 |
| 1 | (0,11,6,2) | 0 | exactly 0 |
| 2 | (1,6,5,3) | 3 | [−.000072944251,−.000032581523] |
| 3 | (3,4,5,3) | 19 | [+.138534624864,+.138575888083] |
| 4 | (5,2,5,3) | 1 | [−.001027462094,−.000987021598] |
| 5 | (7,0,5,3) | 0 | exactly 0 |
| 6 | (9,14,5,3) | 0 | exactly 0 |
| 7 | (11,12,5,3) | 0 | exactly 0 |

Zero-source components are identically independent of s, not transport of a numeric seed or a common absolute logZ. All 96 singleton components and common exterior factors cancel exactly in the 224→256 difference. The two raw measures are evaluated per marked connected block with the same physical factors and native source phases, changing only the four odd measure placements. In the prior arm those four coordinates are true point mass at e0 (a separate radial node with r=0), not numerical approximation nor auxiliary omission. The one ternary leaf rephasing in component3 is verified not to touch one of those fixed coordinates, so it is an honest Haar substitution in both arms. The unmarked arms do not reuse any source coefficients from the 19-mark case. Conditional on fixed complement, log partition derivatives add across genuine disjoint blocks; common constants are not renormalized separately.

The material nonzero fifth-color effect is itself strict. The 224→256 mixed log kss is [0.137434218520,0.137556284961]. Combining with the previously audited 224 certificate (SHA a15b0ca63830aa63c817e8b0fe9e9a1c39a2dc521665fddb06602e89c4a1f1ba) gives release vs all pinned [3.143506646220,3.143687309161], and full original 79-mark conditional log kss [−59.725428170280,−59.725247507239]. The absolute mixed value still concerns fixed complementary odd/even spins, not marginalization or C16 acceptance.

## End-to-end replay

Correctly paired 145-point degree3 and independently 153-point degree4 directed raw integration for each of the six active (component, arm) pairs. The method is the full simultaneous-source transfer in NATIVE48_ORBIT_SHELL_FIFTH_ALL19.md, retaining linear/mixed decorations and both ±1 angular paths. In the old arm angular harmonics at a pinned odd variable vanish exactly beyond the base projection; idle zero-radius, zero-weight rows are not additional mass. General edge tag sign, support and orientation are derived from pinned geometry. Bounds from the previous packet (relative high-l cap <1e−13 per raw channel and polynomial six-jet arithmetic) are checked again with per-block actual phase moments and source counts. All 60 raw interval pairs across the six decisions overlap; signed quotients/subtractions composed in exact Fraction arithmetic.

    python3 native48_orbit_shell_fifth_roster.py > native48_orbit_shell_fifth_roster_geom.json
    python3 native48_orbit_shell_fifth_roster.py 153 > native48_orbit_shell_fifth_roster_geom_153.json
    clang++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math native48_orbit_shell_fifth_roster.cpp -framework Accelerate -o /tmp/c16-fifth-roster
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 153; do
      ell=3; [ "$n" = 145 ] || ell=4
      for c in 2 3 4; do for old in 0 1; do
        name=native48_orbit_shell_fifth_roster_n${n}_c${c}_old${old}
        /usr/bin/time -l /tmp/c16-fifth-roster "$name.txt" "$ell" > "$name.csv" 2> "$name.log" || exit 1
      done; done
    done
    python3 native48_orbit_shell_fifth_roster_exact.py > native48_orbit_shell_fifth_roster_exact.json

Inputs needed: native hypergraph JSON, prior four-color exact JSON, half-neighbor/source definitions (native48_pilot.py/native48_polymer.py/native48_nonflat.py), exact radial nodes helper native48_orbit_shell_twocolor_nodes.py, and interval primitives native48_orbit_shell_fifth_star.cpp. The same generic C++ can print unmarked sectors but is not needed to establish exact zero mixed response there. No sampling, no GPU.
