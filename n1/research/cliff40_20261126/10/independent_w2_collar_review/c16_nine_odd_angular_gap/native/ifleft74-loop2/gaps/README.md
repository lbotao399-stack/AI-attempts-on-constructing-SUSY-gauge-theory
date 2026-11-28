# Actual native nine-odd double cycle: all-angle gap bridge

On the two-cycle restricted graph with 65 other left odds and exterior held, at k=1,s=0, certify BOTH interacting radial variables independently:
    u1 in [-3/5,3/5], u2 in [-3121/5200,-3119/5200],
with every p2 imaginary direction and every unit source direction. Physical mixed derivative upper **-0.063685201370**; physical partition compared to each same-u1, same-direction u2=-3/5 anchor is at least 31151/31200 (same spectators). This connects all three preexisting wide-u2 strips without their former tiny angular cap. It does not fill the full wide u2 × u1 product, full left74, or full 168. u3/u4 remain source-free multiplicative spectators on this restricted graph.

Use actual nine-odd dual nonlinear radial bank and common moving p1 polynomial, not a transfer from the old 8-odd without testing. The stripped live six jets have bivariate degree (144,12); these correspond to p1 real radial t1 in [1/2,2] and p2 angular t in [0,1]. The original common shared e junction uses all 1548 sparse native Gaunt weights. Pair actual p1 marked and unmarked arms at the same radial, keep p1 marked unary, and normalize only after full physical mixed numerator. Global common p2 reflection remains exact, permitting all source axes via four raw directions. Two independent radial rules 145 and 151 overlap all 7540 six-jet rows. The second angular hemisphere uses the exact reciprocal stereographic polynomial t^12 P(1/t), a finite signed integer Bernstein transform with explicit interval arithmetic. This maps p2 imaginary z→−z, x unchanged, and is valid on each raw jet with the same source basis; physical (1+t²)^6 denominator is reciprocal of the same degree.

Two native dual-line forward/reverse checks prove construction provenance: the perpendicular row is the whole previous independent p1-only bank (all 145×4×6 boxes, restoration 1/64). At p1=.6 the entire 13×4×6 angular bank agrees with the independent old p2-radial/angle reverse engine at u2=-.6, for both actual northern and southern parity choices, after restoring exact corresponding source-independent factors. These checks do not interpolate between radial anchors.

The degree432×36 exact signed numerator and common positive denominator are handled with directed outward Bernstein algebra. Finite hemispherical uppers -1.092867650448 and -1.092352937988; pay new .04469 actual two-cycle angular remainder. At variable u2 compare to the now-proven anchor at identical native p1 and identical p2/source directions. Open only the original unmarked p2 C1 even and vary the one literal live spoke. Same-law tilt exp(kD) with |D|≤(4/3)/5200 and source-independent local factor kept only in physical Z. The actual score caps and covariance transport (4*47+48=236) yield added exact allowance .983977736619. No extra closing-mode omission beyond .04469.

## Follow-on full wide-product architecture
The uncomputed full product adds only one 49-entry p2 Bernstein radial dimension, but naively repeats the marked p1 contractor 49 times. A lower-cost fused path exports source/thermal degree96 p1 waves at the true shared e, grouped by the seven incident p2 degrees before introducing any p2 polynomial. Propagate the seven coefficients to w by the original dual primitive, then contract with the independently available degree48 (p2,w) bank and restore the p1 marked unary last. That yields at most 369460 raw rows per angular hemisphere; the second hemisphere still uses exact stereographic reciprocal. No false 49-fold duplicating exterior/source solve needed. Directly cubing all raw rows is quadratic and not credible. Use directed local Bernstein panels and center by multiplying Z by exp(-b*k-a*s) with constant b,a in the panel (mixed log response invariant); normalized J=T/Z−(K/Z)(U/Z)−2(S/Z)(M/Z)+2(S/Z)^2(K/Z), and the translated terms share denominator. Certified panel norms from the hull of directed coefficient ratios Z>0 bound the nonlinear residual, refining only where sign not paid. This last 3D transport/checker is a design, not a verified full-product claim.

## Replay
From /tmp/c16-six.pPUqrn, actual input prerequisites and raw 145/151 are documented in ifleft74-loop2/README.md and continuum/README.md:
    python3 ifleft74-loop2/gaps/make.py
    for s in run gate; do
      clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-loop2/gaps/$s.cpp -o ifleft74-loop2/gaps/$s
    done
    for n in 145 151; do
      ifleft74-loop2/gaps/run native48_orbit_shell_sixth_4ax_input_$n.txt ifleft74/t41.txt ifleft74-loop2/raw$n.csv 0 -3 5 > ifleft74-loop2/gaps/a0-$n.csv
    done
    for s in 0 1; do
      python3 ifleft74-loop2/gaps/check.py $s
      ifleft74-loop2/gaps/gate ifleft74-loop2/gaps/gate$s.txt > ifleft74-loop2/gaps/gate$s.log
    done
    python3 ifleft74-loop2/gaps/finish.py > ifleft74-loop2/gaps/verified.json
~2–3 min with single local CPU. No Git.
