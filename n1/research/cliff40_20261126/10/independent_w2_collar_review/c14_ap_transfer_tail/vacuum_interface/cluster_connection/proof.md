# C14 native untwisted occupation clusters: Schur formula and one actual pair
Source dca73e7869c364b5a1a712f1da1ce65a6974ef6a n1/research/stage25_20261124/source_transfer_theorem.md:7–35,41–88. Archive 704a96b62dbe1f940bbb50c878c1bd1e36f88fdf near_zero_one_source/replay.py:23–35. Full field digest is checked by the included native_point.py.

The projected one-field Fock trace onto occupations restricted to X, divided by the vacuum M00, is R_X. It is positive and monotone under inclusion by positivity of native F. Closing the inside modes in the coherent trace replaces B by B+2kappa P_X, with A and v unchanged. Write G=Q^-1 and D_X=2 kappa J_X for the skew update, J_X=[0,-I;I,0]. Let H_X=D_X^-1+G_XX. For disjoint X,Y, skew Schur complementation gives
  R_(X union Y)/(R_X R_Y) = sqrt det(I + H_Y^-1 G_XY^T H_X^-1 G_XY),
on the positive branch. Identity requires no factorization assumption. Same coherent algebra in two modes with B=2I,A=2 epsilon,2kappa=1/4 gives R_X=R_Y=17/16 and R_XY=145/128, exceeding the product by 1/256. This is an unprojected algebra counterexample, not a claim about the sign in the actual model or after color projection.

Uniform s_min(Q)>=b=1-6kappa by whitening, ||Q||<=L=1+12kappa, and Q is spatial range one. Neumann expansion of Q^-1=(Q†Q)^-1 Q† hence gives ||G_XY|| <= (L/b²)(1-b²/L²)^ceil((distance-1)/2). Woodbury and the positive shifted B bound ||H_X^-1|| by C=2kappa+(2kappa)^2/b. If a certified cross-block bound gives z=C²||G_XY||²<1, then the connected log has absolute upper at most -(min(dim H_X,dim H_Y)/2) log(1-z). The abstract decay bound may be too loose at N=6. Color-twisted terms in the projected trace can have singular local Schur blocks; this relative error argument does not apply inside the signed tetrahedral average.

Replay: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 "$HOME/miniconda3/bin/python" -W error -B cluster.py --native-wilson PATH/wilson_gauge.py --field PATH/start-700050.npy
Native t=0 site (0,0,0) and (3,0,0), indexes 0,108, periodic distance 3; only one archived field is used. Log connected ratio is approximately -3.76268e-5; full rank-24 and direct shifted evaluation agree to about 1.01e-13. Cross norm is floating-point; the displayed optional log envelope needs an outward certified cross-norm to be rigorous. No Haar, Monte Carlo, new dynamics, global color projection or thermal trace. No Git.

The portable check requires exact sibling native_point/check.py bytes (or NATIVE_POINT_CHECK pointing to the same bytes), and the original pinned field/wilson source.
