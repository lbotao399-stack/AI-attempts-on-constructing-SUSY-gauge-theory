# Eighteen actual left odds and fifth physical cycle

Exact minimum and all 13 closure candidates in COMPARE.md, geometry.json and scout.py. Chosen route 11 goes
    a=(7,3,4,5) → (8,3,4,4) → (9,3,4,3) → (9,4,5,3)
      → (9,3,6,3) → (8,3,6,4) → c=(7,3,6,5).
The actual six shared h6 even centers are (8,3,4,5),(9,3,4,4),(9,4,4,3),(9,4,6,3),(9,3,6,4),(8,3,6,5). All phases +1, phase zero. Enable exactly the five odd interiors, leave 56 other left odds and the native outside held. Native five source marks remain unchanged. Touch counts 78 C1 evens and 70 direct bonds. Each endpoint a,c loses one old F7 single-site factor; new intermediates' (direct exp power, F7 power) are (4,2),(3,3),(2,4),(4,2),(5,1).

## Actual new path unit and sign

For each retained angular degree l form physical corridor Lambda_l=H_l W1 H_l ... W5 H_l with actual even kernels, five native unaries and radial Haar at each hidden odd. Keep full directed thermal dual, apply positive Lambda0(a,c) entrywise to each old coupled-g parallel-path mode at matching a,c, before old outer legs. No independent re-averaging of lower paths. 145 and 151 independent finite radial rules overlap all 16 new boundary value/k slots; actual Lambda1/Lambda0 at a=c=.6 in [7e−12,8e−12] strictly, proving exact non-scalar directional feedback. Removing the two old endpoint F7 unaries, the positive corridor monopole at (+.6,+.6) relative to (−.6,−.6) is [.980024912128,.980024932130], so even its dominant radial effect is not a constant replacement. Both full native perpendicular canonical source solves overlap 24 raw components and give true mixed upper **−1.754986264404**. At canonical p2 no broad p2-u transfer required. Whole graph, exterior Haar, and full 74 are not covered.

## Physical transfer guards

All added higher corridor degrees pay (2l+1)*a_l^6, a_l actual compact h6 bound. True Lambda_l physical coefficient k score ≤174+12l from five unary profiles and six even links. Thus uniform omitted new path value and k ratio are ≤1.9926e−8 and ≤7.173301e−6; the precise rational gate uses positive interval ratios. Center mixed thermal E=390 when two old actual evens remain explicit; raw E=694. Re-evaluate all other same-law transfers at these larger caps, never reuse old mixed loss unchanged. New Lambda0 reads only a,c and is fixed within the old conditional g integration, so original monotone Haar dominance and angular Cauchy caps remain true per conditioned a,c,V. Paying prior inner angular remainder with grade 530+4(l+i+j), physical shared-g angular (at larger E), broad p2 radial and new corridor angular yields respective outward costs .078529640187, .350592932579, .066825157239, .000175588942. Finite radial apertures still fit both rules. At a, four h6 incidences after angular parity (each radial degree≤24 with its r^l tracked) plus two F7 and degree48 exp give ≤192. At c, two h6 incidences plus two true h5 outer primitives each ≤74 (including r^l), one F7 and degree48 exp give ≤268 after total parity. New interiors have two h6 positions, at most four F7 and exp degree48, thus ≤192; all below 289.

## Replay
From the native replay root:
    D=ifleft74-cycle5
    python3 $D/scout.py
    python3 $D/rank.py
    python3 $D/make.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off $D/radial.cpp -framework Accelerate -o $D/radial
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      $D/radial "$f" > $D/all$n.csv
      grep '^bank' $D/all$n.csv > $D/raw$n.csv
      ifleft74-cycle3/join "$f" ifleft74/t41.txt $D/raw$n.csv 0 1 > $D/join$n.csv
    done
    python3 $D/check.py > $D/verified.json
See product/ for the full selected rectangle. No Git, samples, GPU or scores. Earlier 13-odd evidence immutable.
