# Independent finite replay of PR #1103 central rank certificates

Immutable tree 3b872498e35ea06d59b82598149c4127bbb4cb64, directory n1/research/overlap_adjoint_20261205/current_rays_20261228. Each exact script fetched from the GitHub blob below was executed without alteration using python3 -I -B -W error - on standard input, with EXIT 0. No source file was written locally and no repository changed. This receipt supplements the frozen physical associated-grade and relative one-loop ratio audit, which independently reviewed the conditional physical argument and ran spin.py/minimum.py.

- wedge.py blob 3f2ad1868cac98d8ff020482cf786277ecc053d2, recorded wedge.txt blob 351773e463fe91cdae89ff867466dad0102c8516. Independent output exactly reproduced:

    wedge characteristic 65521
    length 11 domain 58 active [(2, 6), (3, 2), (4, 4), (5, 8)] read 376 pivots 58
    pivot digest 04ee45310539c3a94a269f4e81505e0dcc5d6633ef74e236539a79a70599d8e4
    length 10 domain 2247 active [(2, 136), (3, 234), (4, 494), (5, 367)] read 10451 pivots 1971
    pivot digest 5bdfaf7eb646e4a7b8c92cef1130e4e49abf0649b6fead2fddd1740506958494
    joint rational inverses 4952
    cohomology upper 218
    PASS

- ray_ten_one.py blob 86048afc995b413ace286774d19835c3e58c040a, recorded ray_ten_one.txt blob c36acd6d3e943fa66d97f56c59e75ec9bb27559f. Independently reproduced configuration indices 0–31, total 1485, the four required cone checks and elimination sequence, final PASS conditional on the three local odd-spin tests; these tests were then independently replayed too.

- ray_local_packed.py blob 5b5dbedcf5d2976492aae1db46cdd3739ed51ad3, recorded ray_local_packed.txt blob db73fb02cb284fa4db14ca9cff95bd197d533220. Independent output exactly:

    lane control PASS
    x y r w n 10 3 6 5 58 ranks 40 18 bound 0
    x y r w n 10 3 6 3 672 ranks 451 221 bound 0
    x y r w n 8 4 6 5 53 ranks 38 15 bound 0
    x y r w n 8 4 6 3 604 ranks 421 183 bound 0
    x y r w n 8 4 6 1 1013 ranks 697 316 bound 0
    x y r w n 7 5 6 5 74 ranks 49 25 bound 0
    x y r w n 7 5 6 3 814 ranks 547 267 bound 0
    x y r w n 7 5 6 1 1339 ranks 895 444 bound 0

These exact replays establish the finite reported rank evidence for the central pure odd upper bound, the one-even necessary elimination and the local cone prerequisites, in addition to the earlier pure-odd lower and two-even tests. They do not replace the analytic proof of the ray transfer/harmonic decomposition or independently re-prove the cone-spectator correspondence. All physical scope still depends on the original selected A First/Product source hypotheses. No numerical g-normalized action, no actual raw Q2, no mass gap, no change of score.
