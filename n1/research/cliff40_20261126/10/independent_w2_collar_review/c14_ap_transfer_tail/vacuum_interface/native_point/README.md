# Stage25 ordered native transfer: one archived spatial slice

Fixed input: recovered original #53 seed 700050 member in the sibling B08 pointwise package (NPY in #160 e6e56819). Use t=0, spatial 6^3, beta=8, m=-1/5184. Untouched #53 wilson_gauge.py can be taken from the pointwise frozen directory. Run Python/NumPy/SciPy with two BLAS threads:

    OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python -B -W error check.py --native-wilson PATH/wilson_gauge.py --field PATH/start-700050.npy

See parent vacuum_interface for exact stage25 order and determinant identity. The check materializes spatial B and antisymmetric A, uses a real Cholesky congruence then a positive Hermitian Gram logdet. It changes the field by fixed local SU(2) coordinate half turns and compares the operators and gauge invariants. The shifted Wilson factor is v=exp(beta*(sum plaquette real trace/2 - 3*Ns^3)); the unshifted value is reported separately. Only one recorded field is used; elapsed time and floating last bits may vary. No physical Haar average, spectral certificate, directed rounding, sampled trace, GPU, or 4D solve.
