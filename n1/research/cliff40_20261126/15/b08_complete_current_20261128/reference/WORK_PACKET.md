# Complete finite-period endpoint investigation

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/physical_sign_4050`. Task `cliff40-15`, Issue149, original
Wilson–Majorana B08.3. Input PR166 commit
`a539cdbd386742764ec36ba1e963eb8bededdca7`, complete tree
`b35ef6f10718326a06236506beaf14146032525e`.

Owned scratch directory: `/workspace/scratch/b6160f8cb825/target4050-sign`.
No canonical file, source normalization, regulator or GitHub reference is changed.

First question: can a sufficiently small fixed positive running constant
provide the required negative numerator endpoint at the very first period
`N=36`? The inherited theorem proves reference positivity only for
nonnegative mass and the opposite endpoint only eventually in period.
The entire original signed mass cap must be checked before applying
fixed-period weak-coupling continuity as an existence argument.

The exploration in `explore_reference.py` is floating-point scouting only;
it is not scientific evidence and earns no exact-check count. A proposed
certificate will evaluate the complete inherited finite Fourier formula
by directed rational interval arithmetic, retaining all 36^3 spatial
labels, both thermal images, all original spinor contractions and the
compact harmonic contribution. A whole-cap enclosure rather than a
finite list of point masses is required.

Even a successful strict whole-cap reference positivity result would
exclude exact finite-period roots only at sufficiently small positive
coupling. It would not address the unit running constant, establish
failure at all positive coupling, or exclude the allowed asymptotic
controlled-residual target. No score credit is claimed prospectively.
