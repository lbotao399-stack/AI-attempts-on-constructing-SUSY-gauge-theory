"""Exact regression reusing the existing pinned flat seam geometry, no simulation."""
from fractions import Fraction as F
from plaquette_holonomy_counter import run as prior
from signed_two_field_conditioning import prediction,A,I,FINE
from itertools import product

def run():
    source=prior()
    assert source['single_marked_factor_ratio']=='1/4'
    # U places a nontrivial flat holonomy on one coarse seam. Hold V=A
    # there, I elsewhere. A one-coarse-site translation moves the seam.
    pts=list(product(range(0,FINE,3),repeat=4))
    E={(x,d) for x in pts for d in range(4)}
    original={e for e in E if prediction(*e,(0,0,0,0),True)==A}
    translated={(tuple((v+3*(j==1))%FINE for j,v in enumerate(x)),d) for x,d in original}
    assert len(original)==len(translated)==27 and not original&translated
    matched=lambda input_support,terminal_support:sum(F(1) if (e in input_support)==(e in terminal_support) else A[0] for e in E)
    a=matched(original,original)
    b=matched(translated,original)
    c=matched(translated,translated)
    # At z=5log2 fixed-terminal ratio is 2^(5*(b−a)); both common Haar normalizers cancel.
    assert a==c==324 and 5*(b-a)==-108
    return {'native_kernel_ratio_translate_fine_only':str(F(2)**(-108)),
            'native_kernel_ratio_simultaneous_translation':'1',
            'scope':'algebraic fixed-field reuse; no physical-source or Calendar test'}
if __name__=='__main__': print(run())
