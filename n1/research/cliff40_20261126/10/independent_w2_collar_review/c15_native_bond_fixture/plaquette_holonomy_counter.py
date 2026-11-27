from itertools import product,combinations
from fractions import Fraction as F
from signed_two_field_conditioning import travel,prediction,check,FINE,A,I

def run():
    E=check()
    n=0
    for x in product(range(FINE),repeat=4):
        for a,b in combinations(range(4),2):
            square=[(a,1),(b,1),(a,-1),(b,-1)]
            assert travel(x,square,True)==travel(x,square,False)==I
            n+=1
    cycle=[(1,1)]*FINE
    assert travel((0,0,0,0),cycle,False)==I
    assert travel((0,0,0,0),cycle,True)==A
    seam=(0,6,0,0)
    assert prediction(seam,1,(0,0,0,0),True)==A
    # z=5 log2; single-bond ratio exp[z(3/5−1)].
    assert 5*(A[0]-1)==-2
    assert F(E['relative_K'][1])==F(1,4)**27
    return {'identical_plaquettes':n,'identity_winding_trace':'1','twisted_winding_trace':'3/5',
            'single_marked_factor_ratio':'1/4','whole_fixed_terminal_ratio':'1/18014398509481984'}
if __name__=='__main__':print(run())
