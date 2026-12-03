"""Verify a rank lift of the native heavy Wilson patch square via integer Gram matrices."""
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent))
from heavy_patch_spectrum import open_field, square_blocks, stencil

B=2**19
S=2*B


def gaussian_gram(real,imag):
    # All entries are binary64 integers. Cauchy bounds absolute partial sums
    # in each dot by the largest squared row norm. No BLAS solver is trusted.
    real=np.ascontiguousarray(real,dtype=np.float64)
    imag=np.ascontiguousarray(imag,dtype=np.float64)
    assert np.isfinite(real).all() and np.isfinite(imag).all()
    assert np.array_equal(real,np.rint(real)) and np.array_equal(imag,np.rint(imag))
    assert max(np.abs(real).max(),np.abs(imag).max())<2**26
    norm=(np.einsum('ij,ij->i',real,real)+np.einsum('ij,ij->i',imag,imag)).max()
    assert norm<2**50
    def dot(a,b):
        return np.einsum('ik,jk->ij',a,b,optimize=False)
    rr=dot(real,real)+dot(imag,imag)
    ir=dot(imag,real)
    return rr.astype(np.int64),(ir-ir.T).astype(np.int64)


def certify(field,center):
    from math import isqrt
    # sqrt(98)/2 is the diagonal in twice the shifted Wilson matrix; stencil returns the integer numerator.
    assert isqrt(98*B**2)//2 < 5*B
    square=square_blocks(stencil(field,center,integer_scale=B))
    # Each common output gives at most twelve Gaussian products; there are
    # at most nine common sites. 2*12*9*(5B)^2 < 2^53.
    assert 2*12*9*(5*B)**2<2**53
    assert np.array_equal(square,square.conj().T)
    exact_real=square.real.astype(np.int64)
    exact_imag=square.imag.astype(np.int64)
    assert np.array_equal(exact_real,square.real) and np.array_equal(exact_imag,square.imag)
    cutoff=33/16
    eigenvalues,q=np.linalg.eigh(square/S**2)
    # Eigenvectors merely propose a low-rank positive correction.
    for margin in (1/32,1/8,1/2):
        cols=q[:,eigenvalues<cutoff+2*margin]
        if cols.shape[1]==0:
            lift_r=np.zeros_like(exact_real); lift_i=np.zeros_like(exact_imag)
        else:
            lift_r,lift_i=gaussian_gram(np.rint(2*S*cols.real),np.rint(2*S*cols.imag))
        # Both lift and square are now exact integers with the common denominator S^2.
        ar=exact_real+lift_r;ai=exact_imag+lift_i
        approx=(ar+1j*ai)/S**2
        np.fill_diagonal(approx,approx.diagonal()-cutoff-margin)
        try:
            chol=np.linalg.cholesky(approx)
        except np.linalg.LinAlgError:
            continue
        fr,fi=gaussian_gram(np.rint(S*chol.real),np.rint(S*chol.imag))
        er=ar-fr;ei=ai-fi
        # Hermitian diagonal dominance; int64 row sums below are range-checked.
        assert max(np.abs(er).max(),np.abs(ei).max())<2**51
        assert (ei.diagonal()==0).all()
        diagonal=np.diag(er).copy()
        np.fill_diagonal(er,0)
        lower=int(np.min(diagonal-(np.abs(er)+np.abs(ei)).sum(axis=1,dtype=np.int64)))
        # True D differs by at most 13/B; the error in D^*D is below 170/B.
        if 16*lower>(33*S**2+16*170*(S**2//B)):
            return dict(rank_upper=cols.shape[1],lower_integer=lower,
                        floating_below=int((eigenvalues<cutoff).sum()),least=float(eigenvalues[0]))
    return dict(rank_upper=972,lower_integer=0,floating_below=int((eigenvalues<cutoff).sum()),
                least=float(eigenvalues[0]))


if __name__=='__main__':
    from pathlib import Path
    import sys
    print(certify(open_field(Path(sys.argv[1])),list(map(int,sys.argv[2:6]))))
